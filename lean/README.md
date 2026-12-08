# Lean 4 cross-check of the RMA core subset

An independent formalization of 17 RMA statement IDs (and the C6.4 auxiliary
rank obligation) in Lean 4 with Mathlib. Scalars are ℚ throughout.
The results and the per-ID table are in [LEAN_REPORT.md](LEAN_REPORT.md).

## Pinned versions

- Toolchain: `leanprover/lean4:v4.36.0` (file `lean-toolchain`).
- Mathlib: tag `v4.36.0` (in `lakefile.toml`). When checked, it resolved to commit `fc4f59e5`.
  After `lake update`, confirm the resolved commit in the generated `lake-manifest.json`.

`.lake/` is not committed. `lake-manifest.json` is committed, so every
transitive Mathlib dependency is pinned by commit.

## Reproduce

```
cd lean
lake update            # resolves Mathlib at the pinned tag
lake exe cache get     # downloads prebuilt Mathlib .olean files
lake env lean RMA/Core.lean
```

`lake build` also works. It prints 8 Lake advisories saying the Mathlib imports are
"designed for use with the module system". These are not proof errors or warnings.

Expected output: 20 `#print axioms` lines, each reading
`[propext, Classical.choice, Quot.sound]`, with no errors and no warnings.
