"""Turn a080035_density.tex (this folder) into a readable HTML page (formulas by MathJax).

Handles only the LaTeX subset the draft uses: sections, theorem-like environments, lists,
tables (tabular, \\multicolumn), figures, verbatim, \\cite, \\ref, \\label, and the usual text
commands. Math is passed to MathJax untouched.

    python sequences/A080035/paper/tex2html.py            # writes a080035_density.html
    python sequences/A080035/paper/tex2html.py --kindle   # also a080035_density_kindle.pdf (headless Edge)
"""
import html
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TEX = os.path.join(HERE, "a080035_density.tex")
BIB = os.path.join(HERE, "refs.bib")
OUT = os.path.join(HERE, "a080035_density.html")

THM = {"theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition", "corollary": "Corollary",
       "definition": "Definition", "example": "Example", "remark": "Remark", "mainthm": "Theorem"}
ACCENTS = {("'", "A"): "\u00c1", ("'", "a"): "\u00e1", ("'", "e"): "\u00e9", ('"', "o"): "\u00f6"}


# ---------------------------------------------------------------- bibliography
def parse_bib(text):
    entries = {}
    for m in re.finditer(r"@(\w+)\s*\{\s*([^,]+),", text):
        kind, key = m.group(1).lower(), m.group(2).strip()
        i, depth = m.end(), 1
        while depth:
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        body = text[m.end():i - 1]
        fields = {}
        for f in re.finditer(r"(\w+)\s*=\s*\{", body):
            j, d = f.end(), 1
            while d:
                d += {"{": 1, "}": -1}.get(body[j], 0)
                j += 1
            fields[f.group(1).lower()] = body[f.end():j - 1]
        entries[key] = (kind, fields)
    return entries


def bib_text(s):
    s = re.sub(r"\\url\{([^}]*)\}", r"\1", s)
    s = s.replace("--", "\u2013")
    for (acc, ch), out in ACCENTS.items():
        s = s.replace("{\\%s%s}" % (acc, ch), out).replace("\\%s%s" % (acc, ch), out)
    return html.escape(s.replace("{", "").replace("}", ""))


def format_entry(kind, f):
    parts = [bib_text(f.get("author", "")), "<i>%s</i>" % bib_text(f.get("title", ""))]
    if kind == "article":
        j = bib_text(f.get("journal", ""))
        vol = f.get("volume", "")
        num = f.get("number", "")
        pages = bib_text(f.get("pages", ""))
        parts.append(j + (" %s" % vol if vol else "") + (" (%s)" % bib_text(num) if num else "")
                     + (", %s" % pages if pages else ""))
    elif kind == "phdthesis":
        parts.append("PhD thesis, " + bib_text(f.get("school", "")))
    if "eprint" in f:
        parts.append("arXiv:%s" % f["eprint"])
    elif "howpublished" in f and "\\url" not in f["howpublished"]:
        parts.append(bib_text(f["howpublished"]))
    parts.append(f.get("year", ""))
    s = ", ".join(p for p in parts if p) + "."
    if "doi" in f:
        d = f["doi"]
        s += ' <a href="https://doi.org/%s">doi:%s</a>.' % (d, html.escape(d))
    for src in (f.get("howpublished", ""), f.get("note", "")):
        for u in re.findall(r"\\url\{([^}]*)\}", src):
            s += ' <a href="%s">%s</a>' % (u, html.escape(u))
    note = re.sub(r"\\url\{[^}]*\}", "", f.get("note", "")).strip()
    if note:
        s += " " + bib_text(note) + "."
    return s


# ---------------------------------------------------------------- converter
class Converter:
    def __init__(self, bib):
        self.bib = bib
        self.sec = 0
        self.sub = 0
        self.appendix = False
        self.thm = 0
        self.main = 0
        self.tab = 0
        self.fig = 0
        self.target = ""
        self.labels = {}
        self.toc = []
        self.cited = []
        self.lists = []
        self.math = []
        self.verb = []
        self.title = self.author = self.date = ""

    # --- protection of math and verbatim
    def protect(self, s):
        def verb(m):
            self.verb.append(m.group(1).strip("\n"))
            return "\n\n@@VERB%d@@\n\n" % (len(self.verb) - 1)
        s = re.sub(r"\\begin\{verbatim\}(.*?)\\end\{verbatim\}", verb, s, flags=re.S)
        lines = []
        for line in s.split("\n"):
            if "@@VERB" in line:
                lines.append(line)
                continue
            lines.append(re.sub(r"(?<!\\)%.*$", "", line))
        s = "\n".join(lines)

        def disp(m):
            self.math.append(("display", m.group(0)))
            return "\n\n@@MATH%d@@\n\n" % (len(self.math) - 1)

        def inl(m):
            self.math.append(("inline", m.group(0)))
            return "@@MATH%d@@" % (len(self.math) - 1)
        s = re.sub(r"\\\[(.*?)\\\]", disp, s, flags=re.S)
        s = re.sub(r"\$(.+?)\$", inl, s, flags=re.S)
        return s

    # --- argument readers
    @staticmethod
    def group(s, i):
        """s[i] == '{': return (content, index after the closing brace)."""
        assert s[i] == "{", s[i:i + 30]
        d, j = 1, i + 1
        while d:
            d += {"{": 1, "}": -1}.get(s[j], 0)
            j += 1
        return s[i + 1:j - 1], j

    @staticmethod
    def opt(s, i):
        if i < len(s) and s[i] == "[":
            j = s.index("]", i)
            return s[i + 1:j], j + 1
        return None, i

    def number(self):
        if self.appendix:
            return chr(ord("A") + self.sec - 1)
        return str(self.sec)

    # --- main walk
    def conv(self, s):
        out = []
        i, n = 0, len(s)
        while i < n:
            c = s[i]
            if c == "\\":
                m = re.match(r"\\([A-Za-z]+\*?|.)", s[i:])
                name = m.group(1)
                i += len(m.group(0))
                i, frag = self.command(name, s, i)
                out.append(frag)
            elif c == "~":
                out.append("\u00a0")
                i += 1
            elif s.startswith("---", i):
                out.append("\u2014")
                i += 3
            elif s.startswith("--", i):
                out.append("\u2013")
                i += 2
            elif s.startswith("``", i):
                out.append("\u201c")
                i += 2
            elif s.startswith("''", i):
                out.append("\u201d")
                i += 2
            elif c in "{}":
                i += 1
            elif c == "<":
                out.append("&lt;")
                i += 1
            elif c == ">":
                out.append("&gt;")
                i += 1
            elif c == "&":
                out.append("&amp;")
                i += 1
            else:
                out.append(c)
                i += 1
        return "".join(out)

    def heading(self, level, title, star):
        if level == 2:
            if not star:
                self.sec += 1
                self.sub = 0
                self.thm = 0
                num = self.number()
                self.target = num
                txt = ("Appendix %s. " % num if self.appendix else "%s " % num) + title
            else:
                txt = title
            anchor = "sec-%d-%s" % (len(self.toc), "x")
            self.toc.append((2, txt, anchor))
            return '\n\n<h2 id="%s">%s</h2>\n\n' % (anchor, txt)
        if not star:
            self.sub += 1
            num = "%s.%d" % (self.number(), self.sub)
            self.target = num
            txt = "%s %s" % (num, title)
        else:
            txt = title
        anchor = "sec-%d-%s" % (len(self.toc), "y")
        self.toc.append((3, txt, anchor))
        return '\n\n<h3 id="%s">%s</h3>\n\n' % (anchor, txt)

    def command(self, name, s, i):
        simple = {"%": "%", "_": "_", "&": "&amp;", "S": "\u00a7", ",": "\u2009", " ": " ",
                  "qquad": "\u2003\u2003", "quad": "\u2003", "noindent": "", "centering": "",
                  "toprule": "", "midrule": "", "bottomrule": "", "hline": "", "\\": "<br>",
                  "maketitle": "@@TITLE@@", "tableofcontents": "@@TOC@@", "bibliographystyle": None,
                  "ldots": "\u2026", "dots": "\u2026"}
        if name in ("'", '"'):
            if s[i] == "{":
                ch, i = self.group(s, i)
            else:
                ch, i = s[i], i + 1
            return i, ACCENTS.get((name, ch), ch)
        if name == "bibliographystyle":
            _, i = self.group(s, i)
            return i, ""
        if name in simple:
            return i, simple[name]
        if name in ("section", "section*", "subsection", "subsection*"):
            t, i = self.group(s, i)
            return i, self.heading(2 if name.startswith("section") else 3, self.conv(t), name.endswith("*"))
        if name == "paragraph":
            t, i = self.group(s, i)
            return i, "\n\n<b>%s</b> " % self.conv(t)
        if name == "texorpdfstring":
            t, i = self.group(s, i)
            _, i = self.group(s, i)
            return i, self.conv(t)
        if name == "appendix":
            self.appendix = True
            self.sec = 0
            return i, ""
        if name in ("title", "author", "date"):
            t, i = self.group(s, i)
            setattr(self, name, self.conv(t))
            return i, ""
        if name == "label":
            k, i = self.group(s, i)
            self.labels[k] = self.target
            return i, '<a id="%s"></a>' % k
        if name in ("ref", "eqref"):
            k, i = self.group(s, i)
            return i, '<a href="#%s">@@REF{%s}@@</a>' % (k, k)
        if name == "cite":
            ks, i = self.group(s, i)
            keys = [k.strip() for k in ks.split(",")]
            for k in keys:
                if k not in self.cited:
                    self.cited.append(k)
            return i, "[" + ", ".join('<a href="#bib-%s">@@CITE{%s}@@</a>' % (k, k) for k in keys) + "]"
        if name in ("emph", "textit"):
            t, i = self.group(s, i)
            return i, "<em>%s</em>" % self.conv(t)
        if name == "textbf":
            t, i = self.group(s, i)
            return i, "<strong>%s</strong>" % self.conv(t)
        if name == "texttt":
            t, i = self.group(s, i)
            return i, "<code>%s</code>" % self.conv(t)
        if name == "url":
            t, i = self.group(s, i)
            return i, '<a href="%s">%s</a>' % (t, html.escape(t))
        if name == "href":
            u, i = self.group(s, i)
            t, i = self.group(s, i)
            return i, '<a href="%s">%s</a>' % (u, self.conv(t))
        if name == "includegraphics":
            _, i = self.opt(s, i)
            f, i = self.group(s, i)
            # embed the SVG twin of the figure, so the page is one self-contained file
            svg = open(os.path.join(HERE, os.path.splitext(f)[0] + ".svg"), encoding="utf-8").read()
            svg = svg[svg.index("<svg"):]
            svg = re.sub(r'(<svg[^>]*?) width="[^"]*" height="[^"]*"', r'\1 width="100%" height="auto"', svg, count=1)
            self.verb.append(("raw", svg))
            return i, "@@VERB%d@@" % (len(self.verb) - 1)
        if name == "caption":
            t, i = self.group(s, i)
            kind, num = self.float_kind
            return i, "<figcaption><b>%s %s.</b> %s</figcaption>" % (kind, num, self.conv(t))
        if name == "item":
            opt, i = self.opt(s, i)
            pre = "</li>" if self.lists[-1][1] else ""
            self.lists[-1][1] = True
            return i, "\n\n%s<li>" % pre + ("<b>%s</b> " % self.conv(opt) if opt else "")
        if name == "bibliography":
            _, i = self.group(s, i)
            return i, "\n\n@@BIB@@\n\n"
        if name == "begin":
            env, i = self.group(s, i)
            return self.begin(env, s, i)
        if name == "end":
            env, i = self.group(s, i)
            return i, self.end(env)
        sys.stderr.write("unknown command \\%s\n" % name)
        return i, ""

    def begin(self, env, s, i):
        if env in THM:
            opt, i = self.opt(s, i)
            if env == "mainthm":
                self.main += 1
                num = chr(ord("A") + self.main - 1)
            else:
                self.thm += 1
                num = "%s.%d" % (self.number(), self.thm)
            self.target = num
            head = "%s %s" % (THM[env], num) + (" (%s)" % self.conv(opt) if opt else "") + "."
            cls = "thm" if env in ("theorem", "lemma", "proposition", "corollary", "mainthm") else "def"
            return i, '\n\n<div class="%s"><span class="head">%s</span> ' % (cls, head)
        if env == "proof":
            opt, i = self.opt(s, i)
            head = (self.conv(opt) if opt else "Proof") + "."
            return i, '\n\n<div class="proof"><span class="head">%s</span> ' % head
        if env in ("itemize", "enumerate"):
            self.lists.append([env, False])
            return i, "\n\n<%s>\n\n" % ("ul" if env == "itemize" else "ol")
        if env in ("table", "figure"):
            _, i = self.opt(s, i)
            if env == "table":
                self.tab += 1
                self.float_kind = ("Table", self.tab)
            else:
                self.fig += 1
                self.float_kind = ("Figure", self.fig)
            self.target = str(self.float_kind[1])
            return i, '\n\n<figure class="%s">' % env
        if env == "tabular":
            _, i = self.group(s, i)
            j = s.index("\\end{tabular}", i)
            body = s[i:j]
            return j + len("\\end{tabular}"), self.tabular(body)
        if env == "abstract":
            return i, '\n\n<div class="abstract"><b>Abstract.</b> '
        if env == "framed":
            return i, '\n\n<div class="draft">'
        if env in ("center", "document"):
            return i, ""
        sys.stderr.write("unknown env %s\n" % env)
        return i, ""

    def end(self, env):
        if env in THM or env == "proof":
            return (" <span class=\"qed\">\u220e</span>" if env == "proof" else "") + "</div>\n\n"
        if env in ("itemize", "enumerate"):
            kind, opened = self.lists.pop()
            return ("</li>" if opened else "") + "</%s>\n\n" % ("ul" if kind == "itemize" else "ol")
        if env in ("table", "figure"):
            return "</figure>\n\n"
        if env in ("abstract", "framed"):
            return "</div>\n\n"
        return ""

    def tabular(self, body):
        rows = [r for r in re.split(r"\\\\", body)]
        out = ["<table>"]
        first = True
        for r in rows:
            r = re.sub(r"\\(toprule|midrule|bottomrule|hline)", "", r).strip()
            if not r:
                continue
            cells = re.split(r"(?<!\\)&", r)
            tag = "th" if first else "td"
            first = False
            tds = []
            for c in cells:
                c = c.strip()
                m = re.match(r"\\multicolumn\{(\d+)\}\{[^}]*\}\{(.*)\}$", c, re.S)
                if m:
                    tds.append('<%s colspan="%s" class="span">%s</%s>' % (tag, m.group(1), self.conv(m.group(2)), tag))
                else:
                    tds.append("<%s>%s</%s>" % (tag, self.conv(c), tag))
            out.append("<tr>" + "".join(tds) + "</tr>")
        out.append("</table>")
        return "".join(out)

    # --- finishing
    def finish(self, body):
        blocks = re.split(r"\n\s*\n", body)
        res = []
        for b in blocks:
            b = b.strip()
            if not b:
                continue
            if re.match(r"<(h2|h3|div|/div|ul|ol|/ul|/ol|li|/li|figure|/figure|table|pre)|@@(MATH|VERB|BIB|TOC|TITLE)", b):
                res.append(b)
            else:
                res.append("<p>%s</p>" % b)
        out = "\n".join(res)

        def math(m):
            kind, src = self.math[int(m.group(1))]
            src = html.escape(src, quote=False)
            return '<div class="math">%s</div>' % src if kind == "display" else src
        out = re.sub(r"@@MATH(\d+)@@", math, out)
        def verb(m):
            v = self.verb[int(m.group(1))]
            if isinstance(v, tuple):
                return '<div class="svg">%s</div>' % v[1]
            return "<pre>%s</pre>" % html.escape(v)
        out = re.sub(r"@@VERB(\d+)@@", verb, out)
        out = re.sub(r"@@REF\{([^}]*)\}@@", lambda m: self.labels.get(m.group(1), "??"), out)
        order = sorted(self.bib, key=lambda k: (re.sub(r"[{}\\']", "", self.bib[k][1].get("author", "")).split()[-1:],
                                                 self.bib[k][1].get("year", "")))
        order = [k for k in order if k in self.cited]
        num = {k: i + 1 for i, k in enumerate(order)}
        out = re.sub(r"@@CITE\{([^}]*)\}@@", lambda m: str(num.get(m.group(1), "?")), out)
        bib = ['<h2 id="references">References</h2>', '<ol class="bib">']
        for k in order:
            bib.append('<li id="bib-%s">%s</li>' % (k, format_entry(*self.bib[k])))
        bib.append("</ol>")
        out = out.replace("@@BIB@@", "\n".join(bib))
        toc = ['<nav class="toc"><b>Contents</b><ul>']
        for lvl, txt, anchor in self.toc:
            txt = re.sub(r'<a id="[^"]*"></a>', "", txt)
            txt = re.sub(r"@@MATH(\d+)@@", lambda m: self.math[int(m.group(1))][1], txt)
            toc.append('<li class="l%d"><a href="#%s">%s</a></li>' % (lvl, anchor, txt))
        toc.append('<li class="l2"><a href="#references">References</a></li></ul></nav>')
        out = out.replace("@@TOC@@", "\n".join(toc))
        title = '<header><h1>%s</h1><p class="author">%s</p><p class="date">%s</p></header>' % (
            self.title, self.author, self.date)
        return out.replace("@@TITLE@@", title)


CSS = """
:root { --ink:#1b1b1a; --muted:#5a5955; --rule:#d9d8d3; --bg:#fdfdfb; --accent:#1c5cab; --box:#f3f2ee; }
@media (prefers-color-scheme: dark) { :root { --ink:#ecebe6; --muted:#b7b5ab; --rule:#3a3936; --bg:#191918;
  --accent:#86b6ef; --box:#242422; } .svg { background:#fcfcfb; border-radius:4px; } }
html { background:var(--bg); }
body { color:var(--ink); background:var(--bg); font:17px/1.6 Georgia, 'Times New Roman', serif;
  max-width:46rem; margin:0 auto; padding:2rem 16px 5rem; }
h1 { font-size:1.7rem; line-height:1.25; margin-bottom:.2rem; }
h2 { font-size:1.3rem; margin-top:2.4rem; border-bottom:1px solid var(--rule); padding-bottom:.2rem; }
h3 { font-size:1.1rem; margin-top:1.8rem; }
a { color:var(--accent); }
.author, .date { color:var(--muted); margin:.1rem 0; }
.draft { border:2px solid #c0392b; padding:.6rem 1rem; margin:1.2rem 0; background:var(--box); }
.abstract { font-size:.95rem; margin:1.2rem 0; }
.thm, .def, .proof { margin:1rem 0; }
.thm { font-style:italic; } .thm .math, .thm em { font-style:normal; }
.def { background:var(--box); padding:.5rem .8rem; border-radius:4px; }
.head { font-weight:bold; font-style:normal; }
.proof .head { font-style:italic; font-weight:normal; }
.qed { float:right; }
.math { overflow-x:auto; margin:.6rem 0; }
figure { margin:1.5rem 0; overflow-x:auto; }
figure img { width:100%; }
figcaption { font-size:.9rem; color:var(--muted); margin-top:.4rem; }
table { border-collapse:collapse; margin:0 auto; font-size:.92rem; }
th, td { padding:.25rem .6rem; border-bottom:1px solid var(--rule); text-align:left; vertical-align:top; }
td.span, th.span { font-style:italic; color:var(--muted); }
pre { background:var(--box); padding:.7rem; overflow-x:auto; font-size:.82rem; line-height:1.4; }
code { font-size:.88em; }
nav.toc { background:var(--box); padding:.6rem 1rem; margin:1.2rem 0; font-size:.92rem; }
nav.toc ul { list-style:none; padding-left:0; margin:.3rem 0; }
nav.toc li.l3 { padding-left:1.4rem; }
ol.bib li { margin-bottom:.4rem; }
"""

MATHJAX_WEB = """<script>window.MathJax = { tex: { inlineMath: [['$','$']], displayMath: [['\\\\[','\\\\]']] } };</script>
<script src="https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-chtml.js" async></script>"""

# For the e-reader PDF: SVG math (no web fonts to wait for), then shrink anything wider than the page.
MATHJAX_KINDLE = """<script>
function fitWide() {
  var page = document.body.clientWidth;
  document.querySelectorAll('mjx-container, figure table, pre').forEach(function (el) {
    var inline = el.tagName === 'MJX-CONTAINER' && el.getAttribute('display') !== 'true';
    var box = inline ? (el.closest('li') ? el.closest('li').clientWidth : page) - 24 : el.parentElement.clientWidth;
    var w = Math.max(el.scrollWidth, el.getBoundingClientRect().width);
    if (w > box) { el.style.zoom = (box / w).toFixed(3); }
  });
  document.body.setAttribute('data-ready', '1');
}
window.MathJax = { tex: { inlineMath: [['$','$']], displayMath: [['\\\\[','\\\\]']] },
  svg: { fontCache: 'global' },
  startup: { pageReady: function () { return MathJax.startup.defaultPageReady().then(fitWide); } } };
</script>
<script src="https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-svg.js"></script>"""

KINDLE_CSS = """
@page { size: 90mm 120mm; margin: 4mm 4mm 5mm; }
html, body { background:#fff; color:#000; }
:root { --ink:#000; --muted:#333; --rule:#999; --bg:#fff; --accent:#000; --box:#eee; }
body { font-size:10.5pt; line-height:1.4; max-width:none; width:82mm; margin:0; padding:0; }  /* = page minus margins, so the shrink step sees the printed width */
h1 { font-size:15pt; } h2 { font-size:13pt; margin-top:1.1rem; break-after:avoid; }
h3 { font-size:11.5pt; margin-top:1rem; break-after:avoid; }
a { text-decoration:none; overflow-wrap:anywhere; }
nav.toc li.l3 { display:none; }
table { font-size:8pt; } th, td { padding:.12rem .3rem; }
pre { white-space:pre; font-size:7pt; overflow:visible; }
.math, figure { overflow:visible; }
mjx-container svg g, mjx-container svg path { stroke:none !important; }
figure, .math { break-inside:avoid; }
"""


def page(body_html, kindle=False):
    return """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Orderly Friedman Density</title>
%s
<style>%s</style></head><body>
<!-- Generated by tex2html.py from a080035_density.tex; do not edit by hand. -->
%s
</body></html>
""" % (MATHJAX_KINDLE if kindle else MATHJAX_WEB, CSS + (KINDLE_CSS if kindle else ""), body_html)


def kindle_pdf(body_html):
    """Print the page on 90 x 120 mm pages (about a Kindle screen) with headless Edge or Chrome."""
    import subprocess
    import tempfile
    scratch = os.path.normpath(os.path.join(HERE, "..", "..", "..", "data", "checkpoints"))  # gitignored, on D:
    os.makedirs(scratch, exist_ok=True)
    tmp = tempfile.mkdtemp(prefix="kindle_", dir=scratch)
    src = os.path.join(tmp, "kindle.html")
    open(src, "w", encoding="utf-8").write(page(body_html, kindle=True))
    pdf = os.path.join(HERE, "a080035_density_kindle.pdf")
    exe = next((p for p in (r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
                            r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
                            r"C:\Program Files\Google\Chrome\Application\chrome.exe") if os.path.exists(p)), None)
    if exe is None:
        sys.exit("no Edge or Chrome found for --kindle")
    subprocess.run([exe, "--headless=new", "--disable-gpu", "--no-pdf-header-footer",
                    "--user-data-dir=" + os.path.join(tmp, "profile"), "--virtual-time-budget=60000",
                    "--print-to-pdf=" + pdf, "file:///" + src.replace(os.sep, "/")], check=True, timeout=300)
    print("wrote", pdf, os.path.getsize(pdf) // 1024, "KB")


def main():
    tex = open(TEX, encoding="ascii").read()
    bib = parse_bib(open(BIB, encoding="ascii").read())
    conv = Converter(bib)
    pre, body = tex.split("\\begin{document}", 1)
    body = body.split("\\end{document}", 1)[0]
    head = conv.protect(pre)
    conv.conv(re.sub(r"\\(newtheorem|theoremstyle|renewcommand|usepackage|documentclass)[^\n]*", "", head))
    body_html = conv.finish(conv.conv(conv.protect(body)))
    open(OUT, "w", encoding="utf-8").write(page(body_html))
    if "--kindle" in sys.argv:
        kindle_pdf(body_html)
    missing = [k for k, v in conv.labels.items() if not v]
    refs = set(re.findall(r"\\ref\{([^}]*)\}", tex))
    print("wrote", OUT, "| labels", len(conv.labels), "| unresolved refs", sorted(refs - set(conv.labels)),
          "| empty labels", missing, "| citations", len(conv.cited), "| missing bib",
          [k for k in conv.cited if k not in bib])


if __name__ == "__main__":
    main()
