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

/-! What the main theorem rests on. It should be Lean's three standard axioms only:
`propext`, `Classical.choice` and `Quot.sound`. -/
#print axioms PtpLean.orderlyFriedman_density_one_base5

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
