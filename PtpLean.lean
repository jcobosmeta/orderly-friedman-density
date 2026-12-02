import PtpLean.Defs
import PtpLean.Makes
import PtpLean.Sanity
import PtpLean.Towers
import PtpLean.Infix
import PtpLean.Positions
import PtpLean.Base5
import PtpLean.Cert
import PtpLean.Cert5
import PtpLean.Main
import PtpLean.Decoding
import PtpLean.Matveev
import PtpLean.Slots
import PtpLean.Threshold
import PtpLean.NestSlots
import PtpLean.NestCheck
import PtpLean.Cert8
import PtpLean.Main8
import PtpLean.Cert9
import PtpLean.Main9
import PtpLean.Reduction
import PtpLean.Ctx10
import PtpLean.Ctx10Levels
import PtpLean.Ctx10Makes
import PtpLean.Ctx10Decode
import PtpLean.Main10
import PtpLean.SlotCheck
import PtpLean.Cert6
import PtpLean.Main6
import PtpLean.Cert7
import PtpLean.Main7
import PtpLean.MatveevProof
import PtpLean.Proved

/-! What the main theorems rest on. It should be Lean's three standard axioms only:
`propext`, `Classical.choice` and `Quot.sound`. Matveev's theorem is proved
(`matveevRational`, from the lean-matveev-theorem dependency), so bases 5, 6 and 7 have no
hypotheses at all; bases 8, 9 and 10 take their counts (`Base8Counts`, `Base9Counts`,
`Base10Counts`), stated as hypotheses (not axioms). The theorems with `MatveevRational` as a
hypothesis are kept, under the names without `_proved`. -/
#print axioms PtpLean.matveevRational
#print axioms PtpLean.orderlyFriedman_density_one_base5
#print axioms PtpLean.orderlyFriedman_density_one_base6_proved
#print axioms PtpLean.orderlyFriedman_density_one_base7_proved
#print axioms PtpLean.orderlyFriedman_density_one_base8_proved
#print axioms PtpLean.orderlyFriedman_density_one_base9_proved
#print axioms PtpLean.orderlyFriedman_density_one_base10_proved

/-! The steps, one by one. -/
#print axioms PtpLean.TowerCert.exists_values
#print axioms PtpLean.count_mul_le
#print axioms PtpLean.piece_zero_mul
#print axioms PtpLean.count5_900
#print axioms PtpLean.orderlyFriedman_infix
#print axioms PtpLean.hasDensityOne_of_windows
#print axioms PtpLean.base5_windows
#print axioms PtpLean.cert5

/-! The decoding lemma (bases 6 to 10): proved from an abstract lower bound `LinFormBound`,
which is a hypothesis of the theorem, not an axiom. -/
#print axioms PtpLean.decode_products
#print axioms PtpLean.decode_sums

/-! Matveev's theorem enters as the hypothesis `MatveevRational` (stated, not proved), so it
never appears among the axioms. -/
#print axioms PtpLean.linFormBound_of_matveev

/-! The kernel's count of layouts, and growth at every length. -/
#print axioms PtpLean.SlotCert.dpCount_le_slotCount
#print axioms PtpLean.SlotCert.dpCount_growth

/-! The explicit thresholds: Matveev's theorem gives the decoders for values below `2^64` and
`2^4096`. -/
#print axioms PtpLean.matveev_threshold
#print axioms PtpLean.matveev_threshold_4096
#print axioms PtpLean.nestDecoder64
#print axioms PtpLean.nestDecoder4096
#print axioms PtpLean.level_step

/-! Bases 6 and 7 as nested certificates. -/
#print axioms PtpLean.SlotCert.toNest
#print axioms PtpLean.nest_growth_of_witnesses

/-! The base-6 certificate and its growth. -/
#print axioms PtpLean.cert6
#print axioms PtpLean.growth6
#print axioms PtpLean.base6_windows

/-! The base-7 certificate and its growth. -/
#print axioms PtpLean.cert7
#print axioms PtpLean.growth7
#print axioms PtpLean.base7_windows

/-! Nested slots (bases 8 and 9) and their certificates. -/
#print axioms PtpLean.NestCert.lv_unique
#print axioms PtpLean.NestCert.nest_growth
#print axioms PtpLean.nest_growth_of_checks
#print axioms PtpLean.growth8
#print axioms PtpLean.base8_windows
#print axioms PtpLean.growth9
#print axioms PtpLean.base9_windows
#print axioms PtpLean.hasDensityOne_of_runs

/-! Base 10: layouts with contexts, their levels, their digits, decoding, and the second moment. -/
#print axioms PtpLean.Ctx.levels_ok
#print axioms PtpLean.Ctx.val_bounds
#print axioms PtpLean.Ctx.val_makes
#print axioms PtpLean.Ctx.slot_eq
#print axioms PtpLean.Ctx.step_eq
#print axioms PtpLean.Ctx.decode
#print axioms PtpLean.card_sq_le_pairs
