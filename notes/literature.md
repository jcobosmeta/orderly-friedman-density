# Literature check: density of orderly ("nice") Friedman numbers (A080035) in bases 5–10

Checked 9 Nov 2026 (open web, OEIS, arXiv, OpenAlex, Semantic Scholar).

## Verdict

- **Density 1 in bases 5–10 (and any base 5–20): nothing found. It looks new.** No paper, preprint, OEIS comment, Friedman page or citing work claims or proves it. Brand's arXiv paper (Oct 2013) proves bases 2, 3, 4 only, says bases 5–27 "still need to be fully addressed", and calls decimal "open". Wikipedia (current) still says base-10 nice Friedman density is "still open".
- **The "n digits make at most ~20.02^n values, so Brand's method fails for base ≥ 21" bound: not found anywhere.** Brand's own Theorem 1 gives (7×4)^l = 28^l, so his method is ruled out for b ≥ 28 (the paper's closing remark: "a gap ... consisting of the bases between 5 and 27 inclusive"). Nobody has published a sharper count. New, at least as a written statement.
- **Caveat on "nothing found":** this covers what the open web, OEIS, arXiv, OpenAlex and Semantic Scholar index. The Parabola 2017 article has now been read (nothing new, see table). I could not read the Springer 2025 book chapter (Gupta) or zbMATH/MathSciNet reviews. Both are expository or reviews, so a hidden density result is very unlikely, but the Gupta chapter is worth a look before a paper goes out. I did not get a Google Scholar "cited by" list (no direct access); OpenAlex and Semantic Scholar stand in for it.

## Sources, one line each

| Source | What it says |
|---|---|
| [Brand, "Friedman numbers have density 1", Discrete Appl. Math. 161(16–17) (2013) 2389–2395, doi:10.1016/j.dam.2013.05.027](https://doi.org/10.1016/j.dam.2013.05.027) (zbMATH 1288.11008) | Ordinary Friedman numbers (any digit order) have density 1, in every base. Introduces the "infix" method and the Lemma (some s with N_b(s)^(s-3)/s > b^L(s)). |
| [Brand, "On the density of nice Friedmans", arXiv:1310.2390](https://arxiv.org/abs/1310.2390) ([HTML](https://ar5iv.arxiv.org/html/1310.2390)) | 6 pages, never published in a journal. Proves density 1 for nice Friedman numbers in bases 2, 3, 4 via growth-rate polynomials (e.g. x^6 − x^5 − 3x^4 − 13x^3 − 59x^2 − 369x − 2279 for base 4, P(4) < 0). Theorem 1: for b ≥ 28, |span'(s)| < (7·4)^L(s) < b^L(s), so the infix method cannot work. Says the gap "bases between 5 and 27 inclusive ... still needs to be fully addressed", and "the interesting case of decimal nice Friedman numbers remains open". |
| [Brand, "On the density of Friedman numbers", Parabola 53(1) (2017)](https://www.parabola.unsw.edu.au/node/42) (PDF [vol53_no1_1](https://parabola.unsw.edu.au/sites/default/files/2024-03/vol53_no1_1.pdf)) | **Read (user supplied the PDF).** Expository proof of the DAM result. Section 8 ("Next stop: the nice ones and the vampires") restates arXiv:1310.2390: density 1 only for binary, ternary, quaternary nice Friedmans; "not known whether the same method also works for higher bases and, specifically, for the decimals (although, for bases of representation higher than 27 the method is known to break down)"; "The density of neither nice Friedman numbers nor Vampire numbers is presently known." Cites no new result, no 20.02 bound. Confirms the state of knowledge as of 2017. |
| Brand, PhD thesis *Computing with arbitrary and random numbers*, Monash University, 2013 ([doi:10.4225/03/58b503991f38d](https://doi.org/10.4225/03/58b503991f38d)) | **Read 9 Nov 2026.** Appendix B (pp. 137–154) holds the Friedman-number results: density 1 in every base, and nice Friedman numbers in bases 2, 3, 4 (Theorem 23), with the same 28^l bound (Theorem 22) and the same gap "between 5 and 27 inclusive". The "deep connections" Brand mentions are with the thesis's subject, integer RAMs with arithmetic and shift operations: their operation sets resemble Friedman's, and a tool from the RAM chapters (the O vectors of Chapter 3) is reused for other bases (B.7). Nothing on bases 5 to 27 or on counts sharper than 28^l. Useful for us: **Theorem 19 (p. 142) is the infix with its digit budget**, `(a × (0 + 10)^(L(s)r) + (10^(L(s)r) − 1)/(10^L(s) − 1) × s) × 10^k + 0 + … + 0 + b`, with r = r′·s and k made by c_k = (s − 2)·r′ − C copies of s. That is the referee's repair, so cite Theorem 19 for it; our S = 357357 is Brand's s. |
| [OEIS A080035](https://oeis.org/A080035) | Links: Brand's DAM paper (not the nice-Friedman preprint), Cobos del Álamo's table (2026), Friedman page, Numberphile, Gupta book 2025. Comments only note A252483 and A156954. No density claim. |
| [OEIS A036057](https://oeis.org/A036057) | Brand's DAM paper, "a(n) ~ n". Nothing on nice Friedmans or bases. |
| [Erich Friedman, Problem of the Month, Aug 2000](https://erich-friedman.github.io/mathmagic/0800) (updated to 2026) | Cites Brand's DAM paper. Nice counts by length (1–7 digits: 0, 0, 3, 11, 93, 530, 3591). Mentions "Madeline Birchfield, 2020, generalized this result to arbitrary bases", but "this result" is Kaminsky's infinitely-many-prime-Friedman-numbers result, **not density**. Does not mention Brand's nice-Friedman preprint at all. Has "Friedman numbers in other bases" tables (small examples only). |
| [Wikipedia, Friedman number](https://en.wikipedia.org/wiki/Friedman_number) | Brand: density 1 for all Friedman numbers in any base; also for binary, ternary, quaternary nice; "The case of base-10 nice Friedman numbers is still open." Nothing for bases 5–9. |
| [OpenAlex: works citing the DAM paper](https://api.openalex.org/works?filter=cites:W2036643488) | 2 citers: Brand's own arXiv nice-Friedmans paper and Brand, "P-RAM vs. RP-RAM", TCS 2017 (unrelated to Friedman numbers beyond a passing cite). The arXiv paper itself has 0 citers. |
| [Semantic Scholar: citers of the DAM paper](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.dam.2013.05.027/citations?fields=title,year) | Same two. (The arXiv paper's list hit a rate limit; OpenAlex shows 0.) |
| [arXiv full-text search "Friedman numbers"](https://arxiv.org/search/?query=%22Friedman+numbers%22&searchtype=all) | Exactly one result: arXiv:1310.2390. Same for "nice/orderly Friedman" in abstracts. |
| Gupta, *Digital Invariants and Narcissistic Numbers*, Springer 2025, ch. 21 (doi:[10.1007/978-981-97-2465-9_21](https://doi.org/10.1007/978-981-97-2465-9_21)) | Popular book, linked from A080035/A036057. Not read; paywalled. Expected to be a survey of Friedman numbers. |
| [Ron Kaminsky, ff-compute](https://github.com/RonKaminsky/ff-compute) | Software to produce Friedman formulas for large random numbers. About individual numbers, not density. |

## Things to fix or watch in our own text

- Birchfield (2020) is about prime Friedman numbers in all bases, not density. Don't cite it as a density result.
- Brand's preprint is arXiv-only (no journal version found). Cite it as arXiv:1310.2390.
- Brand's bound is in the paper as "(7×4)^l": 7 operations (six binary plus a leading unary minus) × Catalan bound 4^l. Our 20.02^n must be stated as a sharper count of *distinct values* with its own proof; it appears in no source.
- Brand's actual statement is "the claims do not immediately imply density is not 1" for b ≥ 28: the method fails, not the truth. Same caveat applies to b ≥ 21.
- Friedman's page counts of nice numbers by length (up to 7 digits) could be used as a cross-check of our computed terms.

## Suggested next step before writing up

- Email Michael Brand (address on the arXiv paper) and Erich Friedman; both would know of any unpublished work.
- Read Gupta's chapter 21 if reachable.
