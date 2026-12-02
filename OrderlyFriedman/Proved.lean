import OrderlyFriedman.MatveevProof
import OrderlyFriedman.Main
import OrderlyFriedman.Main6
import OrderlyFriedman.Main7
import OrderlyFriedman.Main8
import OrderlyFriedman.Main9
import OrderlyFriedman.Main10

/-!
# The main theorems with Matveev's theorem proved

`MatveevRational` is now a theorem (`MatveevProof.lean`, from the Lean proof of Matveev's
theorem). So bases 5, 6 and 7 rest on nothing but Lean's three standard axioms, and bases 8, 9
and 10 only on their computed counts.
-/

namespace OrderlyFriedman

/-- **Base 6, unconditional.** -/
theorem orderlyFriedman_density_one_base6_proved : HasDensityOne (OrderlyFriedman 6) :=
  orderlyFriedman_density_one_base6 matveevRational

/-- **Base 7, unconditional.** -/
theorem orderlyFriedman_density_one_base7_proved : HasDensityOne (OrderlyFriedman 7) :=
  orderlyFriedman_density_one_base7 matveevRational

/-- **Base 8, given only its counts.** -/
theorem orderlyFriedman_density_one_base8_proved (hC : Base8Counts) :
    HasDensityOne (OrderlyFriedman 8) :=
  orderlyFriedman_density_one_base8 matveevRational hC

/-- **Base 9, given only its counts.** -/
theorem orderlyFriedman_density_one_base9_proved (hC : Base9Counts) :
    HasDensityOne (OrderlyFriedman 9) :=
  orderlyFriedman_density_one_base9 matveevRational hC

/-- **Base 10, given only its counts.** -/
theorem orderlyFriedman_density_one_base10_proved (hC : Base10Counts) :
    HasDensityOne (OrderlyFriedman 10) :=
  orderlyFriedman_density_one_base10 matveevRational hC

end OrderlyFriedman
