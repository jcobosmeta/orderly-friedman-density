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
import PtpLean.ThresholdSharp
import PtpLean.Levels
import PtpLean.NestSlots
import PtpLean.NestCheck
import PtpLean.Cert8
import PtpLean.Main8
import PtpLean.Cert9
import PtpLean.Main9
import PtpLean.Reduction
import PtpLean.Main10
import PtpLean.SlotCheck
import PtpLean.Cert6
import PtpLean.Main6
import PtpLean.Cert7
import PtpLean.Main7

/-! What the main theorems rest on. It should be Lean's three standard axioms only:
`propext`, `Classical.choice` and `Quot.sound`. Bases 6 to 9 also take Matveev's theorem, as the
hypothesis `MatveevRational` of the statement (not an axiom); bases 8 and 9 also take their
counts (`Base8Counts`, `Base9Counts`), likewise hypotheses. Base 10 takes one hypothesis,
`Base10Counts`, which covers its counts and the decoding (Matveev's theorem included). -/
#print axioms PtpLean.orderlyFriedman_density_one_base5
#print axioms PtpLean.orderlyFriedman_density_one_base6
#print axioms PtpLean.orderlyFriedman_density_one_base7
#print axioms PtpLean.orderlyFriedman_density_one_base8
#print axioms PtpLean.orderlyFriedman_density_one_base9
#print axioms PtpLean.orderlyFriedman_density_one_base10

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
#print axioms PtpLean.decode
#print axioms PtpLean.exists_threshold

/-! Matveev's theorem enters as the hypothesis `MatveevRational` (stated, not proved), so it
never appears among the axioms. -/
#print axioms PtpLean.linFormBound_of_matveev
#print axioms PtpLean.exists_threshold_of_matveev

/-! The slot encoding (bases 6 to 10): distinct values from layouts, and growth at every length. -/
#print axioms PtpLean.SlotCert.count_le_card
#print axioms PtpLean.SlotCert.dpCount_le_slotCount
#print axioms PtpLean.SlotCert.dpCount_growth

/-! The explicit threshold: Matveev's theorem gives the decoder for values below `2^64`. -/
#print axioms PtpLean.matveev_threshold
#print axioms PtpLean.decoder64
#print axioms PtpLean.matveev_threshold_4096
#print axioms PtpLean.decode_sums_T
#print axioms PtpLean.matveev_threshold_half
#print axioms PtpLean.level_step

/-! The base-6 certificate and its growth. -/
#print axioms PtpLean.cert6
#print axioms PtpLean.growth6
#print axioms PtpLean.base6_windows

/-! The base-7 certificate and its growth. -/
#print axioms PtpLean.cert7
#print axioms PtpLean.growth7
#print axioms PtpLean.base7_windows

/-! Nested slots (bases 8 to 10) and the base-8 certificate. -/
#print axioms PtpLean.NestCert.lv_unique
#print axioms PtpLean.NestCert.nest_growth
#print axioms PtpLean.nest_growth_of_checks
#print axioms PtpLean.growth8
#print axioms PtpLean.base8_windows
#print axioms PtpLean.growth9
#print axioms PtpLean.base9_windows
#print axioms PtpLean.hasDensityOne_of_runs
