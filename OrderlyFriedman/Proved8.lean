/-
# Base 8 with no hypotheses

`Base8Counts` is a theorem (`Cert8Counts.lean`), and so is `MatveevRational` (`MatveevProof.lean`).
So base 8 rests on nothing but Lean's three standard axioms, as bases 5, 6 and 7 do. The version
that takes the counts as a hypothesis stays in `Proved.lean`
(`orderlyFriedman_density_one_base8_proved`).
-/
import OrderlyFriedman.MatveevProof
import OrderlyFriedman.Main8
import OrderlyFriedman.Cert8Counts

namespace OrderlyFriedman

/-- **Base 8, unconditional.** -/
theorem orderlyFriedman_density_one_base8_unconditional : HasDensityOne (OrderlyFriedman 8) :=
  orderlyFriedman_density_one_base8 matveevRational base8Counts

end OrderlyFriedman
