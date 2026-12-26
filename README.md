# A one-sided discrepancy bound for rational intervals and large (k, ℓ)-sum-free subsets

**Kai Huang · Nankai University**

This project formalizes Theorem 1.1 and Corollary 1.2. The argument uses an auxiliary prime and a reflected interval to obtain exact cancellation on a translated grid.

## Main results

**Rational intervals.** Fix $I=[\alpha,\beta)$ with rational endpoints $0<\alpha<\beta<1$. There is a constant $c_I>0$ such that for every set $A$ of $N\ge 1$ positive integers,

$$
\max_{0\le x<1}\left|\left\{a\in A:\{ax\}\in I\right\}\right|
\ge N(\beta-\alpha)+c_I\sqrt{\log N}.
$$

Here $\{ax\}$ denotes the fractional part. The bound also holds for the open interval $(\alpha,\beta)$.

**Sum-free subsets.** For every pair of integers $k>\ell\ge 1$ there is a constant $c_{k,\ell}>0$ such that every set $A$ of $N\ge 1$ positive integers contains a subset $B$ satisfying

$$
kB\cap\ell B=\varnothing,\qquad
|B|\ge\frac{N}{k+\ell}+c_{k,\ell}\sqrt{\log N}.
$$

Summands may repeat. With $D=k^2-\ell^2$, one can take all the elements of $A$ that a single maximizing dilation sends into $[\ell/D,k/D)$.

The [proof of the spacing estimate (3.3)](Spacing.md) derives the bound of Han and Zhong from two estimates of Koukoulopoulos, Maynard and Yang. It also explains how the argument relates to the Lean proof.

## Reproduce the verification

With [elan](https://github.com/leanprover/elan) installed, run these commands from the project root. They fetch the Mathlib cache, build the proof and report the axioms of the eight statements below.

```bash
lake exe cache get
lake build SumFree
```

Run `bash verify.sh` to export the statements and their dependencies, check them with Nanoda and replay them in the Lean kernel. Run `bash verify.sh --all` for the extended check. This adds `leanchecker-paranoid`, `lean4lean`, `con-leche --verified` and `con-ron --verified`. The script uses the executables in the pinned Lean toolchain. The export and the axiom policy are written to `.lake/verification/`.

The project uses [Lean 4.35.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc2). Its Linux x86-64 and macOS arm64 release archives include the exporter and all six checkers. The [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) and [erdos-lean](https://github.com/hongjin-he/erdos-lean/tree/efede9693a3192e324bc092e5510f16a2aff1804). Keep the manifest unchanged to use the tested revisions.

## Statements

Names in the table belong to `KLS.Reflection` except for `KLS.han_zhong_spacing`. The interval endpoints in Theorem 1.1 are represented by integers `0 < s < t < D` with a common denominator `D`.

| Paper | Lean theorem | Source |
|---|---|---|
| Theorem 1.1, half-open interval | `rational_interval` | [SumFree.lean](SumFree.lean) |
| Theorem 1.1, open interval | `open_interval` | [SumFree.lean](SumFree.lean) |
| Corollary 1.2, maximizing hit set | `fixed_interval` | [ReflectedBound.lean](SumFree/ReflectedBound.lean) |
| Corollary 1.2, existence of a subset | `sumset_bound` | [ReflectedBound.lean](SumFree/ReflectedBound.lean) |
| Lemma 2.1, reflection identity | `reflection_sum` | [Reflection.lean](SumFree/Reflection.lean) |
| Lemma 2.1, cancellation | `cancellation` | [Reflection.lean](SumFree/Reflection.lean) |
| Equation (2.2) in real coordinates for the sum-free interval | `indicator_identity` | [ReflectedBound.lean](SumFree/ReflectedBound.lean) |
| Equation (3.3), spacing of reduced fractions | `KLS.han_zhong_spacing` | [Spacing.lean](SumFree/Spacing.lean) |

The simultaneous right shift at the endpoints is proved in `perturb_to_open`. The lower bound on the measure in Lemma 3.1 is `mass` in [ReflectedMass.lean](SumFree/ReflectedMass.lean). The averaging identity, estimate at the origin and energy inequality in Section 4 are `recursion`, `origin_bound` and `Process.count` in [PrimeLayers.lean](SumFree/PrimeLayers.lean).

## Verification record

On 26 December 2026, all six checks in `bash verify.sh --all` passed on x86-64 Linux at Nankai University. Nanoda checked 70,548 declarations in the export of the eight statements above. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The uncompressed export contains 525,850,729 bytes. Its SHA-256 digest is `62501f4e4cf85bc5f19bbba0af57ae14f3320868b3143432ca7527f419c671f5`.

## Credits

The proof extends the argument of [Han and Zhong](https://arxiv.org/abs/2611.38923v1). GPT-6.3 and Gemini Neon both assisted the author in developing the ideas behind the proof and in writing the manuscript.

[PairCount.lean](SumFree/PairCount.lean) adapts the finite overlap argument from HongJin He's [Duffin–Schaeffer formalization](https://github.com/hongjin-he/erdos-lean/tree/efede9693a3192e324bc092e5510f16a2aff1804/ErdosLean/DuffinSchaeffer). See [NOTICE](NOTICE) and [LICENSE](LICENSE).
