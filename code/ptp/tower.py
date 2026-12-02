"""Core helpers: digit splits, power towers with 0/1 collapses, perfect powers."""

from __future__ import annotations

import math
from functools import lru_cache

INF = math.inf  # marker for "bigger than the cap"

SUPERSCRIPT = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def tower(chunks: tuple[int, ...], cap: int) -> int | float | None:
    """Evaluate chunks[0]^chunks[1]^... top-down (right-associative).

    Returns the exact value if it is <= cap, INF if it is larger,
    or None if the tower is undefined (it contains 0^0).
    0^x = 0 and 1^x = 1 for any positive x, even an astronomically large one.
    """
    v: int | float = chunks[-1]
    if v > cap:
        v = INF
    log_cap = math.log2(cap) + 1
    for c in reversed(chunks[:-1]):
        if c == 0:
            if v == 0:
                return None  # 0^0
            v = 0
        elif c == 1 or v == 0:
            v = 1
        elif v == INF or v * math.log2(c) > log_cap:
            v = INF
        else:
            r = c**v
            v = r if r <= cap else INF
    return v


@lru_cache(maxsize=1 << 16)
def splits(s: str) -> tuple[tuple[int, ...], ...]:
    """All ways to cut a digit string into chunks, keeping order.

    A chunk can't have a leading zero, except the single digit "0".
    """
    out = []
    for i in range(1, len(s) + 1):
        head = s[:i]
        if len(head) > 1 and head[0] == "0":
            break
        if i == len(s):
            out.append((int(head),))
        else:
            out.extend((int(head),) + rest for rest in splits(s[i:]))
    return tuple(out)


def iroot(n: int, k: int) -> int:
    """Floor of the k-th root of n, exact for big integers."""
    if n < 2:
        return n
    # Start just above the root (float estimate from log2, so huge n work too): from above,
    # Newton only goes down. From below it overshoots to about n/k^k and crawls back for ages.
    e = math.log2(n) / k * (1 + 1e-12) + 1e-12
    r = int(2**e) + 1 if e < 1000 else (int(2 ** (e % 1 + 52)) + 1) << (int(e) - 52)
    # Newton steps to fix float error
    while True:
        nr = ((k - 1) * r + n // r ** (k - 1)) // k
        if abs(nr - r) <= 1:
            break
        r = nr
    while r**k > n:
        r -= 1
    while (r + 1) ** k <= n:
        r += 1
    return r


def minimal_base(n: int) -> tuple[int, int]:
    """Write n = b^f with the largest possible f. Returns (b, f); f = 1 if n is not a perfect power."""
    if n < 4:
        return n, 1
    for f in range(n.bit_length(), 1, -1):
        r = iroot(n, f)
        if r > 1 and r**f == n:
            return r, f
    return n, 1


def exact_log(c: int, b: int) -> int | None:
    """j such that c == b^j, or None."""
    if c < b:
        return None
    j = 0
    while c % b == 0:
        c //= b
        j += 1
    return j if c == 1 else None


def perfect_powers(limit: int):
    """Yield (n, b, f) for every perfect power n = b^f <= limit, with b minimal and f >= 2.

    Each n appears exactly once. Not in sorted order.
    """
    top = math.isqrt(limit)
    is_power = bytearray(top + 1)  # sieve: is_power[b] = 1 if b is itself a perfect power
    for a in range(2, math.isqrt(top) + 1):
        p = a * a
        while p <= top:
            is_power[p] = 1
            p *= a
    for b in range(2, top + 1):
        if is_power[b]:
            continue  # its powers come from a smaller base
        n, f = b * b, 2
        while n <= limit:
            yield n, b, f
            n *= b
            f += 1


def sup(n: int) -> str:
    return str(n).translate(SUPERSCRIPT)


def fmt_tower(chunks) -> str:
    return "^".join(str(c) for c in chunks)


def fmt_root(k: int, inner: str, index_is_digit: bool = False) -> str:
    """√(x) for a free square root, ᵏ√(x) otherwise, plain x for k = 1.

    When the root index is one of the number's digits it's always shown, even for 2.
    """
    if k == 1:
        return inner
    mark = "√" if k == 2 and not index_is_digit else sup(k) + "√"
    return f"{mark}({inner})"
