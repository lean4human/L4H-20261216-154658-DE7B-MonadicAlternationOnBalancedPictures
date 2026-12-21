# Arbitrarily large witnesses for the hierarchy on square pictures

Lean verifies that Grandjean's balanced-picture conjecture is equivalent to the following assertion. At each level there is one higher-level sentence over a fixed finite alphabet such that every proposed lower-level equivalent disagrees with it on arbitrarily large square pictures. The uniform witnesses needed from level two onward remain open.

Every positive square satisfies the polynomial balance conditions. The choice with both parameters equal to one admits exactly squares. To pass from separation on squares to arbitrarily large disagreements, suppose a lower-level sentence agrees above a fixed bound. The finitely many small pictures can be described by first-order formulas. A row-existence test selects the small-size replacement inside the first-order matrix of the lower-level sentence, preserving its entire monadic prefix. This would give agreement on all squares, contradicting separation.

The square reduction also appears in the public discussion. The address formulas adapt the earlier finite-exception argument for the related Boolean closure question. Here the replacement preserves a prescribed monadic prefix. [Registered source](https://github.com/lean4human/L4H-20261216-154658-DE7B-MonadicAlternationOnBalancedPictures/blob/f337e9f415ac562a4e5a22590b1c9aa96429704e/README.md) · [Square reduction](https://github.com/lean4human/L4H-20261216-154658-DE7B-MonadicAlternationOnBalancedPictures/issues/2#issuecomment-7791024448) · [Finite-exception argument](https://github.com/lean4human/L4H-20261216-154658-DE7F-SquareMSOBooleanClosureOfEMSO/pull/3)

## Verification

From the repository root, with the pinned Lean environment and mathlib cache available, run

```sh
set -eu
repo_root="$(pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$repo_root/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_root/research/balanced-picture-large-witnesses/"*.lean "$build_dir/"
cd lean/environment
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target Address PrefixSplice FiniteSquareCompiler LargeSquareSeparation; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
' sh "$build_dir"
```

The Lean 4.35.0 axiom audit for `SquarePictures.target_iff_arbitrarily_large_square_separation` reports `propext`, `Classical.choice` and `Quot.sound`.

Original research and exposition are provided under CC BY 4.0.
