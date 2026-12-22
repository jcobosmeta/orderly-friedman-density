import OrderlyFriedman.Defs
import OrderlyFriedman.Makes
import OrderlyFriedman.Sanity
import OrderlyFriedman.Towers
import OrderlyFriedman.Infix
import OrderlyFriedman.Positions
import OrderlyFriedman.Base5
import OrderlyFriedman.Cert
import OrderlyFriedman.Cert5
import OrderlyFriedman.Main
import OrderlyFriedman.Decoding
import OrderlyFriedman.Matveev
import OrderlyFriedman.Slots
import OrderlyFriedman.Threshold
import OrderlyFriedman.NestSlots
import OrderlyFriedman.NestCheck
import OrderlyFriedman.Cert8
import OrderlyFriedman.Main8
import OrderlyFriedman.Cert9
import OrderlyFriedman.Main9
import OrderlyFriedman.Reduction
import OrderlyFriedman.Ctx10
import OrderlyFriedman.Ctx10Levels
import OrderlyFriedman.Ctx10Makes
import OrderlyFriedman.Ctx10Decode
import OrderlyFriedman.Main10
import OrderlyFriedman.SlotCheck
import OrderlyFriedman.Cert6
import OrderlyFriedman.Main6
import OrderlyFriedman.Cert7
import OrderlyFriedman.Main7
import OrderlyFriedman.MatveevProof
import OrderlyFriedman.Proved
import OrderlyFriedman.PackCheck
import OrderlyFriedman.PackCount
import OrderlyFriedman.Cert8Counts
import OrderlyFriedman.Proved8

/-! What the main theorems rest on. It should be Lean's three standard axioms only:
`propext`, `Classical.choice` and `Quot.sound`. Matveev's theorem is proved
(`matveevRational`, from the lean-matveev-theorem dependency), so bases 5, 6, 7 and 8 have no
hypotheses at all (base 8: `…_base8_unconditional`, with `Base8Counts` proved in
`Cert8Counts.lean`; the version that takes it as a hypothesis is kept); bases 9 and 10 take their
counts (`Base9Counts`, `Base10Counts`), stated as hypotheses (not axioms). The theorems with `MatveevRational` as a
hypothesis are kept, under the names without `_proved`. -/
#print axioms OrderlyFriedman.matveevRational
#print axioms OrderlyFriedman.orderlyFriedman_density_one_base5
#print axioms OrderlyFriedman.orderlyFriedman_density_one_base6_proved
#print axioms OrderlyFriedman.orderlyFriedman_density_one_base7_proved
#print axioms OrderlyFriedman.orderlyFriedman_density_one_base8_proved
#print axioms OrderlyFriedman.orderlyFriedman_density_one_base8_unconditional
#print axioms OrderlyFriedman.orderlyFriedman_density_one_base9_proved
#print axioms OrderlyFriedman.orderlyFriedman_density_one_base10_proved

/-! The steps, one by one. -/
#print axioms OrderlyFriedman.TowerCert.exists_values
#print axioms OrderlyFriedman.count_mul_le
#print axioms OrderlyFriedman.piece_zero_mul
#print axioms OrderlyFriedman.count5_900
#print axioms OrderlyFriedman.orderlyFriedman_infix
#print axioms OrderlyFriedman.hasDensityOne_of_windows
#print axioms OrderlyFriedman.base5_windows
#print axioms OrderlyFriedman.cert5

/-! The decoding lemma (bases 6 to 10): proved from an abstract lower bound `LinFormBound`,
which is a hypothesis of the theorem, not an axiom. -/
#print axioms OrderlyFriedman.decode_products
#print axioms OrderlyFriedman.decode_sums

/-! Matveev's theorem enters as the hypothesis `MatveevRational` (stated, not proved), so it
never appears among the axioms. -/
#print axioms OrderlyFriedman.linFormBound_of_matveev

/-! The kernel's count of layouts, and growth at every length. -/
#print axioms OrderlyFriedman.SlotCert.dpCount_le_slotCount
#print axioms OrderlyFriedman.SlotCert.dpCount_growth

/-! The explicit thresholds: Matveev's theorem gives the decoders for values below `2^64` and
`2^4096`. -/
#print axioms OrderlyFriedman.matveev_threshold
#print axioms OrderlyFriedman.matveev_threshold_4096
#print axioms OrderlyFriedman.nestDecoder64
#print axioms OrderlyFriedman.nestDecoder4096
#print axioms OrderlyFriedman.level_step

/-! Bases 6 and 7 as nested certificates. -/
#print axioms OrderlyFriedman.SlotCert.toNest
#print axioms OrderlyFriedman.nest_growth_of_witnesses

/-! The base-6 certificate and its growth. -/
#print axioms OrderlyFriedman.cert6
#print axioms OrderlyFriedman.growth6
#print axioms OrderlyFriedman.base6_windows

/-! The base-7 certificate and its growth. -/
#print axioms OrderlyFriedman.cert7
#print axioms OrderlyFriedman.growth7
#print axioms OrderlyFriedman.base7_windows

/-! Nested slots (bases 8 and 9) and their certificates. -/
#print axioms OrderlyFriedman.NestCert.lv_unique
#print axioms OrderlyFriedman.NestCert.nest_growth
#print axioms OrderlyFriedman.nest_growth_of_checks
#print axioms OrderlyFriedman.growth8
#print axioms OrderlyFriedman.base8Counts
#print axioms OrderlyFriedman.base8_windows
#print axioms OrderlyFriedman.growth9
#print axioms OrderlyFriedman.base9_windows
#print axioms OrderlyFriedman.hasDensityOne_of_runs

/-! Base 10: layouts with contexts, their levels, their digits, decoding, and the second moment. -/
#print axioms OrderlyFriedman.Ctx.levels_ok
#print axioms OrderlyFriedman.Ctx.val_bounds
#print axioms OrderlyFriedman.Ctx.val_makes
#print axioms OrderlyFriedman.Ctx.slot_eq
#print axioms OrderlyFriedman.Ctx.step_eq
#print axioms OrderlyFriedman.Ctx.decode
#print axioms OrderlyFriedman.card_sq_le_pairs
