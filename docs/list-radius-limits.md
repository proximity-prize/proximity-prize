# Why the binary-lower score stops at 64.00 bits

This note records a negative result so the question is not re-investigated: **the
binary-lower score cannot exceed 64.00 bits using the pairwise Johnson bound or
Guruswami–Sudan as formalized in ArkLib.** Both bounds share one ceiling, and that
ceiling sits 80 agreement positions short of the 64.01-bit threshold.

## Exact numbers

Profile: `n = 2^21 = 2097152`, `k = 2^20 = 1048576`, `D = k - 1 = 1048575`.

The score in `score.txt` is centibits `c`, with

```
(1 - δ)^128 ≤ claimedError c = 2^(-c/100)
⟹ δ ≥ 1 - 2^(-c/12800)
```

| quantity | value |
|---|---|
| `c = 6400` requires | `δ ≥ 0.292893218813`, i.e. `A ≤ 1482910.4004` |
| `c = 6401` requires | `δ ≥ 0.292931509110`, i.e. `A ≤ 1482830.0998` |
| pairwise Johnson requires | `A² > n·D = 2199021158400`, i.e. `A ≥ 1482910` |
| Guruswami–Sudan ceiling (`m → ∞`) | `A ≥ 1482910` — **identical** |
| **gap to 64.01** | **`A` short by 80, `δ` short by 0.000038099** |

The submitted radius `78622925/268435456` gives `A = 1482910.4`, which satisfies
`A ≥ 1482910` (Johnson) and `A ≤ 1482910.4004` (64.00 bits) simultaneously — that
exact fit is why 64.00 is attainable and 64.01 is not.

## Why the two ceilings coincide

**Pairwise Johnson** (`Code.finset_card_le_pairwiseJohnson`) is applied in
`P64List.lean` and needs `A² > n·D`.

**Guruswami–Sudan** with multiplicity `m` needs a bivariate `Q` of `(1, k-1)`-weighted
degree `D_Q` that

- vanishes to multiplicity `m` at all `n` points: `mono(D_Q) > n·m(m+1)/2`, where
  `mono(D) = #{(a,b) : a + (k-1)·b ≤ D}`;
- is killed by every candidate codeword: `D_Q < m·A`.

Solving the first inequality for the minimal `D_Q` and substituting into the second
gives a required agreement `A` that decreases in `m` and converges to
`√(n·(k-1))` — the same threshold as the pairwise Johnson bound. ArkLib's own
`GuruswamiSudan.Basic` states this as `gs_johnson k n m = 1 - √(k/n) - √(k/n)/(2m)`,
which is bounded above by `1 - √(k/n)` for every finite `m`.

So the multiplicity parameter buys radius *up to* Johnson and never beyond it.

## Exact verification

```python
n, k = 2**21, 2**20
D = k - 1

def mono(Dq):                       # monomials with a + (k-1)*b <= Dq
    B = Dq // D
    return (B + 1) * (Dq + 1) - D * B * (B + 1) // 2

def min_D(need):                    # smallest Dq with mono(Dq) > need
    lo, hi = 0, 1
    while mono(hi) <= need:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mono(mid) > need:
            hi = mid                # answer is <= mid
        else:
            lo = mid + 1            # answer is > mid
    return lo

for m in (1, 2, 8, 128, 8192, 65536, 1 << 20, 1 << 24):
    Dq = min_D(n * m * (m + 1) // 2)
    t = Dq // m + 1                 # smallest t with m*t > Dq
    print(m, Dq, t, 1 - t / n)
```

Output (abridged): `m=1 → 0.250000`, `m=2 → 0.250000`, `m=8 → 0.281250`,
`m=128 → 0.292089`, `m=8192 → 0.292881`, `m=65536 → 0.292892`,
`m=1048576 → 0.292893410`, `m=16777216 → 0.292893410`. The sequence is monotone
increasing and stops at the pairwise Johnson value.

## Ruled out

An earlier working note claimed Guruswami–Sudan with multiplicity 2 reaches radius
`0.370` for this profile, well above the target. That figure does not reproduce: it
matches `1 - ρ^(2/3)` for `ρ = 1/2`, which is not the Guruswami–Sudan radius. The
correct multiplicity-2 radius here is `0.250000`, below both the Johnson bound and
the current submission.

## What would be required

Reaching 64.01 bits needs a list-size argument that beats the pairwise Johnson bound
by 80 agreement positions. Neither ArkLib's Johnson theorem nor its Guruswami–Sudan
machinery does; the gap would need a different tool (linear-programming/Fourier
bounds on the list size), which is separate research and is not known to be
available here.
