import Lake
open Lake DSL

package «lqg-ball-bdy-dim» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require «lqg-metric-kpz» from git
  "https://github.com/ewaingwynne/lqg-metric-kpz.git" @ "608463dac49393d7a9afdebac2ab9c1c7ea47f24"

@[default_target]
lean_lib LQGBallBdyDim where
  globs := #[.submodules `LQGBallBdyDim]
