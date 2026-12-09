import Lake
open Lake DSL

package «lqg-ball-bdy-dim» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require «lean-formalizations» from git
  "https://github.com/leobon12/lean-formalizations.git" @ "d9e0f7d6fdb53cffae901e4744693e82cc24f204"

-- M0 (pending Q1): `require «lqg-metric-kpz» from git
--   "https://github.com/ewaingwynne/lqg-metric-kpz.git" @ "608463d…"`

@[default_target]
lean_lib LQGBallBdyDim where
  globs := #[.submodules `LQGBallBdyDim]
