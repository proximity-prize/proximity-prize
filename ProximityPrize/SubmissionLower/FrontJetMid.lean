import ProximityPrize.SubmissionLower.FrontJetHigh
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace Aster71.Contact
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem ndA4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=30) Dp Dp)
 have eq:(30:Form k)*(z^4*T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) =
  ((-30)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((-3)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((45)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((30)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  ((-120)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((40)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  ((-25)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
  ((-40)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((-15)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
  ((60)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((90)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
  ((180)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((-180)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
  z^9*((-5)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
   (-2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[SevenTen.expand00113 α β (hi.trans (by decide:6≤7)),SevenTen.expand11111 α β (hi.trans (by decide:6≤7)),SevenTen.expand01111 α β (hi.trans (by decide:6≤7)),SevenTen.expand00022 α β (hi.trans (by decide:6≤7)),SevenTen.expand00111 α β (hi.trans (by decide:6≤7)),SevenTen.expand00002 α β (hi.trans (by decide:6≤7)),SevenTen.expand00003 α β (hi.trans (by decide:6≤7)),SevenTen.nbj6 α β (hi.trans (by decide:6≤7)),SevenTen.expand00001 α β (hi.trans (by decide:6≤7)),SevenTen.expand00013 α β (hi.trans (by decide:6≤7)),SevenTen.expand00011 α β (hi.trans (by decide:6≤7)),SevenTen.expand00122 α β (hi.trans (by decide:6≤7)),SevenTen.expand00112 α β (hi.trans (by decide:6≤7)),SevenTen.expand00012 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nni8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have eq:(6:Form k)*(z^8*T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
  ((8)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (pd 3 (T H))))))) +
  ((12)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (pd 3 (T H))))))) +
  ((-4)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 3 (T H))))))) +
  ((-3)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  z^9*((-24)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
   (3)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
   (-48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
   (-144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
   (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
   (4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
   (-144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
   (-120)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
   (48)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
   (-18)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
   (-24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
   (18)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
   (-32)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (-13)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[SevenTen.nb3p α β (hi.trans (by decide:6≤7)),SevenTen.nm9d α β (hi.trans (by decide:6≤7)),SevenTen.ndp0 α β (hi.trans (by decide:6≤7)),SevenTen.expand000013 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem ndA6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-3)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 1 (pd 2 (pd 3 H)))) =
  ((-3)*z^3)*(pd 0 (pd 1 (pd 2 (T H)))) +
  ((-3)*z^0)*(pd 0 (pd 3 (pd 3 (T H)))) +
  ((-3)*z^0)*(pd 1 (pd 2 (pd 3 (T H)))) +
  ((3)*z^1)*(pd 0 (pd 2 (pd 3 (T H)))) +
  ((3)*z^2)*(pd 0 (pd 1 (pd 3 (T H)))) +
  ((3)*z^1)*(pd 1 (pd 2 (pd 2 (T H)))) +
  ((-1)*z^0)*(pd 2 (pd 2 (pd 2 (T H)))) +
  z^9*((1)*z^0*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[SevenTen.expand012 α β (hi.trans (by decide:6≤7)),SevenTen.nbj8 α β (hi.trans (by decide:6≤7)),SevenTen.expand123 α β (hi.trans (by decide:6≤7)),SevenTen.expand023 α β (hi.trans (by decide:6≤7)),SevenTen.expand013 α β (hi.trans (by decide:6≤7)),SevenTen.expand122 α β (hi.trans (by decide:6≤7)),SevenTen.na18 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 3 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnj8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^7*T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
  ((-1)*z^3)*(pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
  ((1)*z^0)*(pd 1 (pd 2 (pd 3 (pd 3 (T H))))) +
  z^9*((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
   (-2)*z^1*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
   (1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H))))):=by
  rw[SevenTen.nbj7 α β (hi.trans (by decide:6≤7)),SevenTen.nb3u α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnj9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=144) Dp Dp)
 have eq:(144:Form k)*(z^7*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) =
  ((-6)*z^0)*(pd 0 (pd 1 (pd 2 (pd 2 (pd 3 (T H)))))) +
  ((1)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (pd 2 (T H)))))) +
  ((4)*z^0)*(pd 1 (pd 1 (pd 1 (pd 2 (pd 3 (T H)))))) +
  z^9*((-48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
   (48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
   (-12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
   (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
   (12)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
   (5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
   (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[SevenTen.nm9h α β (hi.trans (by decide:6≤7)),SevenTen.ndp2 α β (hi.trans (by decide:6≤7)),SevenTen.ndp3 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnk0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=240) Dp Dp)
 have eq:(240:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) =
  ((-5)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((4)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((5)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  z^9*((-160)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
   (30)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
   (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
   (40)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
   (-4)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[SevenTen.expand011112 α β (hi.trans (by decide:6≤7)),SevenTen.na26 α β (hi.trans (by decide:6≤7)),SevenTen.na0h α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem ndA9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
  ((4)*z^4)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  ((6)*z^0)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-4)*z^3)*(pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
  ((-6)*z^0)*(pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-3)*z^2)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((4)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((8)*z^1)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((-6)*z^2)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  z^9*((-4)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
   (-3)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[SevenTen.expand0002 α β (hi.trans (by decide:6≤7)),SevenTen.na0Q α β (hi.trans (by decide:6≤7)),SevenTen.expand0003 α β (hi.trans (by decide:6≤7)),SevenTen.na5V α β (hi.trans (by decide:6≤7)),SevenTen.expand1111 α β (hi.trans (by decide:6≤7)),SevenTen.na17 α β (hi.trans (by decide:6≤7)),SevenTen.expand1112 α β (hi.trans (by decide:6≤7)),SevenTen.expand0022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnl5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h3
 have hd3:z^(min m 9)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^6*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) =
  ((4)*z^2)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
  ((-6)*z^0)*(pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H)))))) +
  ((-6)*z^0)*(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) +
  ((-3)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((6)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((4)*z^0)*(pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H)))))) +
  z^9*((-4)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
   (8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
   (-6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
   (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
   (-4)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
   (-4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
   (1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  ((144)*z^6)*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
  rw[SevenTen.expand00023 α β (hi.trans (by decide:6≤7)),SevenTen.ndo7 α β (hi.trans (by decide:6≤7)),SevenTen.nb3t α β (hi.trans (by decide:6≤7)),SevenTen.nbk0 α β (hi.trans (by decide:6≤7)),SevenTen.expand11112 α β (hi.trans (by decide:6≤7)),SevenTen.ndp1 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnl6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have eq:(180:Form k)*(z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
  ((10)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) +
  ((15)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
  ((15)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
  ((-30)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((18)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((-18)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  z^9*((-10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
   (-30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
   (-18)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
   (-30)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (-10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[SevenTen.expand000222 α β (hi.trans (by decide:6≤7)),SevenTen.expand000023 α β (hi.trans (by decide:6≤7)),SevenTen.na16 α β (hi.trans (by decide:6≤7)),SevenTen.expand000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand000003 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nng9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-2)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^2*T (pd 3 (pd 3 H))) =
  ((1)*z^2)*(pd 2 (pd 2 (T H))) +
  ((1)*z^0)*(pd 3 (pd 3 (T H))) +
  ((-2)*z^1)*(pd 2 (pd 3 (T H))):=by
  rw[SevenTen.expand22 α β (hi.trans (by decide:6≤7)),SevenTen.na5W α β (hi.trans (by decide:6≤7)),SevenTen.expand23 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 h₀)) _) (dvd_mul_of_dvd_right (partial_local 3 (partial_local 3 h₀)) _)) (dvd_mul_of_dvd_right (partial_local 2 (partial_local 3 h₀)) _))
theorem nng8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 5-1)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=1)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^1*T (pd 3 (pd 3 H))) =
  ((1)*z^1)*(pd 2 (pd 2 (T H))) +
  ((-2)*z^0)*(pd 2 (pd 3 (T H))) +
  z^5*((1)*z^2*T (pd 0 (pd 0 H))):=by
  rw[SevenTen.expand22 α β (hi.trans (by decide:6≤7)),SevenTen.expand23 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 h₀)) _) (dvd_mul_of_dvd_right (partial_local 2 (partial_local 3 h₀)) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nng7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 2-0)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=0)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^0*T (pd 3 (pd 3 H))) =
  ((1)*z^0)*(pd 2 (pd 2 (T H))) +
  z^2*((-12)*z^1*T (pd 0 (pd 3 H)) +
   (-1)*z^4*T (pd 0 (pd 0 H))):=by
  rw[SevenTen.expand22 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 h₀)) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))
theorem nnh2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-3)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have eq:(108:Form k)*(z^3*T (pd 0 (pd 3 (pd 3 H)))) =
  ((3)*z^1)*(pd 1 (pd 2 (pd 2 (T H)))) +
  ((-1)*z^3)*(pd 1 (pd 1 (pd 1 (T H)))) +
  ((3)*z^1)*(pd 1 (pd 1 (pd 3 (T H)))) +
  ((-6)*z^0)*(pd 1 (pd 2 (pd 3 (T H)))) +
  z^9*((1)*z^0*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[SevenTen.expand122 α β (hi.trans (by decide:6≤7)),SevenTen.expand111 α β (hi.trans (by decide:6≤7)),SevenTen.expand113 α β (hi.trans (by decide:6≤7)),SevenTen.expand123 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnh1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 6-2)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^2*T (pd 0 (pd 3 (pd 3 H)))) =
  ((1)*z^1)*(pd 0 (pd 2 (pd 2 (T H)))) +
  ((-2)*z^0)*(pd 0 (pd 2 (pd 3 (T H)))) +
  z^6*((1)*z^1*T (pd 0 (pd 0 (pd 1 H))) +
   (1)*z^2*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[SevenTen.expand022 α β (hi.trans (by decide:6≤7)),SevenTen.expand023 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nnh0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 3-1)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^1*T (pd 0 (pd 3 (pd 3 H)))) =
  ((1)*z^0)*(pd 0 (pd 2 (pd 2 (T H)))) +
  z^3*((-12)*z^0*T (pd 0 (pd 1 (pd 3 H))) +
   (-12)*z^1*T (pd 0 (pd 0 (pd 3 H))) +
   (-1)*z^3*T (pd 0 (pd 0 (pd 1 H))) +
   (-1)*z^4*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[SevenTen.expand022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem nnh5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^4*T (pd 0 (pd 0 (pd 3 (pd 3 H))))) =
  ((1)*z^2)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-2)*z^1)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))):=by
  rw[SevenTen.expand0022 α β (hi.trans (by decide:6≤7)),SevenTen.na0Q α β (hi.trans (by decide:6≤7)),SevenTen.na0P α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _))
theorem nnh4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 0 (pd 0 (pd 3 (pd 3 H))))) =
  ((1)*z^1)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((-2)*z^0)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
  z^7*((1)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
   (2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
   (1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[SevenTen.expand0022 α β (hi.trans (by decide:6≤7)),SevenTen.na0P α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _))
theorem nnh3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  exact h6
 have hd6:z^(min m 4)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by rw[he6,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have eq:(108:Form k)*(z^2*T (pd 0 (pd 0 (pd 3 (pd 3 H))))) =
  ((-2)*z^2)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  ((3)*z^0)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  z^4*((2)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
   (-36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
   (3)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
   (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
   (-1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
  ((12)*z^2)*T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
  rw[SevenTen.expand0002 α β (hi.trans (by decide:6≤7)),SevenTen.expand0022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _)) (dvd_mul_of_dvd_right hd6 _))
theorem nnh8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
  ((-2)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
  ((1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))):=by
  rw[SevenTen.expand00023 α β (hi.trans (by decide:6≤7)),SevenTen.nbj4 α β (hi.trans (by decide:6≤7)),SevenTen.expand00022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _))
theorem nnh7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he6:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h6
 have hd6:z^(min m 8)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by rw[he6,map_zero];exact dvd_zero _
 have he1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  exact h1
 have hd1:z^(min m 8)∣T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by rw[he1,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h3
 have hd3:z^(min m 8)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=360) Dp Dp)
 have eq:(360:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
  ((-15)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
  ((-20)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
  ((10)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  ((15)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
  ((80)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((-60)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((1)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-15)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((70)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-70)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  z^8*((-10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
   (-20)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
   (-5)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
   (4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  ((-240)*z^4)*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  ((30)*z^4)*T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  ((-720)*z^4)*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
  rw[SevenTen.expand00003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00023 α β (hi.trans (by decide:6≤7)),SevenTen.expand00022 α β (hi.trans (by decide:6≤7)),SevenTen.expand00001 α β (hi.trans (by decide:6≤7)),SevenTen.expand00013 α β (hi.trans (by decide:6≤7)),SevenTen.expand00113 α β (hi.trans (by decide:6≤7)),SevenTen.expand11111 α β (hi.trans (by decide:6≤7)),SevenTen.expand01111 α β (hi.trans (by decide:6≤7)),SevenTen.expand00111 α β (hi.trans (by decide:6≤7)),SevenTen.expand00011 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)) (dvd_mul_of_dvd_right hd6 _)) (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnh6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he6:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h6
 have hd6:z^(min m 5)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by rw[he6,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
  ((-1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  z^5*((1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
   (3)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
   (-12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
   (3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
   (-6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
   (1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  ((12)*z^3)*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
  rw[SevenTen.expand00002 α β (hi.trans (by decide:6≤7)),SevenTen.expand00022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _)) (dvd_mul_of_dvd_right hd6 _))
theorem nni0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he6:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h6
 have hd6:z^(min m 9)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by rw[he6,map_zero];exact dvd_zero _
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 have hd1:z^(min m 9)∣T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by rw[he1,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h3
 have hd3:z^(min m 9)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=3240) Dp Dp)
 have eq:(3240:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
  ((-20)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((-37)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((120)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((-180)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
  ((-270)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  ((-3)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((330)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((-210)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((240)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((57)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) +
  ((-45)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((20)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  z^9*((25)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
   (-36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
   (53)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (28)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
  ((-1080)*z^5)*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  ((150)*z^5)*T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  ((-4320)*z^5)*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by
  rw[SevenTen.expand000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand000023 α β (hi.trans (by decide:6≤7)),SevenTen.expand000011 α β (hi.trans (by decide:6≤7)),SevenTen.expand011111 α β (hi.trans (by decide:6≤7)),SevenTen.expand000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand000113 α β (hi.trans (by decide:6≤7)),SevenTen.expand000111 α β (hi.trans (by decide:6≤7)),SevenTen.expand000001 α β (hi.trans (by decide:6≤7)),SevenTen.expand000122 α β (hi.trans (by decide:6≤7)),SevenTen.expand001111 α β (hi.trans (by decide:6≤7)),SevenTen.na5T α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)) (dvd_mul_of_dvd_right hd6 _)) (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnh9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he6:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h6
 have hd6:z^(min m 6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by rw[he6,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have eq:(180:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
  ((-6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((6)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  z^6*((-5)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
   (-20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
   (-60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
   (-30)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
   (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
   (-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
  ((120)*z^4)*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
  rw[SevenTen.expand000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand000022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _)) (dvd_mul_of_dvd_right hd6 _))
theorem ndB0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^5*T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
  ((2)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) +
  ((-27)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((90)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-9)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((60)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((30)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((60)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-220)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-45)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((-60)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((180)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) +
  ((-240)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
  ((240)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) +
  z^10*((-3)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (-1)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[SevenTen.expand000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand001111 α β (hi.trans (by decide:6≤7)),SevenTen.expand011111 α β (hi.trans (by decide:6≤7)),SevenTen.expand000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand000113 α β (hi.trans (by decide:6≤7)),SevenTen.expand000111 α β (hi.trans (by decide:6≤7)),SevenTen.expand000001 α β (hi.trans (by decide:6≤7)),SevenTen.na5T α β (hi.trans (by decide:6≤7)),SevenTen.expand000011 α β (hi.trans (by decide:6≤7)),SevenTen.expand000122 α β (hi.trans (by decide:6≤7)),SevenTen.expand000012 α β (hi.trans (by decide:6≤7)),SevenTen.expand000112 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem ndB2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 1 (pd 2 (pd 3 H)))) =
  ((-3)*z^3)*(pd 0 (pd 1 (pd 2 (T H)))) +
  ((1)*z^3)*(pd 1 (pd 1 (pd 1 (T H)))) +
  ((-3)*z^1)*(pd 1 (pd 1 (pd 3 (T H)))) +
  ((3)*z^0)*(pd 1 (pd 2 (pd 3 (T H)))) +
  ((-3)*z^1)*(pd 0 (pd 2 (pd 3 (T H)))) +
  ((3)*z^2)*(pd 0 (pd 1 (pd 3 (T H)))) +
  ((-1)*z^0)*(pd 2 (pd 2 (pd 2 (T H)))) +
  ((3)*z^2)*(pd 0 (pd 2 (pd 2 (T H)))):=by
  rw[SevenTen.expand012 α β (hi.trans (by decide:6≤7)),SevenTen.expand111 α β (hi.trans (by decide:6≤7)),SevenTen.expand113 α β (hi.trans (by decide:6≤7)),SevenTen.expand123 α β (hi.trans (by decide:6≤7)),SevenTen.expand023 α β (hi.trans (by decide:6≤7)),SevenTen.expand013 α β (hi.trans (by decide:6≤7)),SevenTen.na18 α β (hi.trans (by decide:6≤7)),SevenTen.expand022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _))
theorem nnp5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^8*T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
  ((-1)*z^4)*(pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
  ((1)*z^1)*(pd 1 (pd 2 (pd 3 (pd 3 (T H))))) +
  z^10*((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
   (-2)*z^1*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
   (1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H))))):=by
  rw[SevenTen.nbj7 α β (hi.trans (by decide:6≤7)),SevenTen.nb3u α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnp7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=48) Dp Dp)
 have eq:(48:Form k)*(z^8*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) =
  ((-4)*z^0)*(pd 0 (pd 1 (pd 2 (pd 3 (pd 3 (T H)))))) +
  ((1)*z^0)*(pd 1 (pd 2 (pd 2 (pd 2 (pd 2 (T H)))))) +
  ((-2)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (pd 3 (T H)))))) +
  z^10*((60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
   (-8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
   (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
   (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
   (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
   (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[SevenTen.nm9i α β (hi.trans (by decide:6≤7)),SevenTen.nm9n α β (hi.trans (by decide:6≤7)),SevenTen.nm9j α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnp8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=360) Dp Dp)
 have eq:(360:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) =
  ((-10)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 3 (T H))))))) +
  ((6)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((5)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  z^10*((-240)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
   (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
   (-20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
   (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
   (40)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
   (5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (-1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[SevenTen.ndp0 α β (hi.trans (by decide:6≤7)),SevenTen.na26 α β (hi.trans (by decide:6≤7)),SevenTen.na0h α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem ndB4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he3:(pd 0 (pd 1 (pd 2 (pd 3 H))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h3
 have hd3:z^(min m 10)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
  ((4)*z^4)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  ((6)*z^0)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-4)*z^3)*(pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
  ((6)*z^0)*(pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((3)*z^2)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-4)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((-16)*z^1)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((-6)*z^2)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((12)*z^1)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((8)*z^0)*(pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((4)*z^3)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-12)*z^1)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
  ((288)*z^4)*T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
  rw[SevenTen.expand0002 α β (hi.trans (by decide:6≤7)),SevenTen.na0Q α β (hi.trans (by decide:6≤7)),SevenTen.expand0003 α β (hi.trans (by decide:6≤7)),SevenTen.na5V α β (hi.trans (by decide:6≤7)),SevenTen.expand1111 α β (hi.trans (by decide:6≤7)),SevenTen.na17 α β (hi.trans (by decide:6≤7)),SevenTen.expand1112 α β (hi.trans (by decide:6≤7)),SevenTen.expand0022 α β (hi.trans (by decide:6≤7)),SevenTen.expand0122 α β (hi.trans (by decide:6≤7)),SevenTen.na5U α β (hi.trans (by decide:6≤7)),SevenTen.expand0111 α β (hi.trans (by decide:6≤7)),SevenTen.expand0113 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnq8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have eq:(6:Form k)*(z^8*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) =
  ((1)*z^4)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
  ((-3)*z^1)*(pd 0 (pd 0 (pd 2 (pd 3 (pd 3 (T H)))))) +
  z^10*((-1)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
   (18)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
   (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
   (3)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
   (2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[SevenTen.expand00023 α β (hi.trans (by decide:6≤7)),SevenTen.ndo8 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnq9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^8*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
  ((20)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (pd 3 (T H))))))) +
  ((-15)*z^0)*(pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (pd 2 (T H))))))) +
  ((90)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H))))))) +
  ((-144)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  z^10*((-20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
   (3600)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
   (360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
   (-45)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
   (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
   (-720)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
   (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (49)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[SevenTen.nb3p α β (hi.trans (by decide:6≤7)),SevenTen.nm9f α β (hi.trans (by decide:6≤7)),SevenTen.nm9l α β (hi.trans (by decide:6≤7)),SevenTen.na26 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnm3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 0 (pd 3 (pd 3 H)))) =
  ((1)*z^2)*(pd 0 (pd 2 (pd 2 (T H)))) +
  ((1)*z^0)*(pd 0 (pd 3 (pd 3 (T H)))) +
  ((-2)*z^1)*(pd 0 (pd 2 (pd 3 (T H)))):=by
  rw[SevenTen.expand022 α β (hi.trans (by decide:6≤7)),SevenTen.nbj8 α β (hi.trans (by decide:6≤7)),SevenTen.expand023 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 3 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _))
theorem nnm5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 6-2)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^2*T (pd 0 (pd 3 (pd 3 H)))) =
  ((1)*z^1)*(pd 0 (pd 2 (pd 2 (T H)))) +
  ((-2)*z^0)*(pd 0 (pd 2 (pd 3 (T H)))) +
  z^6*((1)*z^1*T (pd 0 (pd 0 (pd 1 H))) +
   (1)*z^2*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[SevenTen.expand022 α β (hi.trans (by decide:6≤7)),SevenTen.expand023 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nnm4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 3-1)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^1*T (pd 0 (pd 3 (pd 3 H)))) =
  ((1)*z^0)*(pd 0 (pd 2 (pd 2 (T H)))) +
  z^3*((-12)*z^0*T (pd 0 (pd 1 (pd 3 H))) +
   (-12)*z^1*T (pd 0 (pd 0 (pd 3 H))) +
   (-1)*z^3*T (pd 0 (pd 0 (pd 1 H))) +
   (-1)*z^4*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[SevenTen.expand022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem nnm6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^4*T (pd 0 (pd 0 (pd 3 (pd 3 H))))) =
  ((1)*z^2)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-2)*z^1)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))):=by
  rw[SevenTen.expand0022 α β (hi.trans (by decide:6≤7)),SevenTen.na0Q α β (hi.trans (by decide:6≤7)),SevenTen.na0P α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _))
theorem nnm8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 0 (pd 0 (pd 3 (pd 3 H))))) =
  ((1)*z^1)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((-2)*z^0)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
  z^7*((1)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
   (2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
   (1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[SevenTen.expand0022 α β (hi.trans (by decide:6≤7)),SevenTen.na0P α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _))
theorem nnm7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  exact h5
 have hd5:z^(min m 4)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have eq:(108:Form k)*(z^2*T (pd 0 (pd 0 (pd 3 (pd 3 H))))) =
  ((-2)*z^2)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  ((3)*z^0)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  z^4*((2)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
   (-36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
   (3)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
   (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
   (-1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
  ((12)*z^2)*T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
  rw[SevenTen.expand0002 α β (hi.trans (by decide:6≤7)),SevenTen.expand0022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _)) (dvd_mul_of_dvd_right hd5 _))
theorem nnm9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
  ((-2)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
  ((1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))):=by
  rw[SevenTen.expand00023 α β (hi.trans (by decide:6≤7)),SevenTen.nbj4 α β (hi.trans (by decide:6≤7)),SevenTen.expand00022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _))
theorem nnn1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 have hd5:z^(min m 8)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by rw[he5,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h3
 have hd3:z^(min m 8)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=1440) Dp Dp)
 have eq:(1440:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
  ((-20)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  ((20)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
  ((-80)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
  ((70)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  ((-10)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  ((1)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-15)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((20)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((10)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
  ((20)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
  z^8*((20)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
   (10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
   (35)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
   (14)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  ((120)*z^4)*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  ((-720)*z^4)*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
  rw[SevenTen.expand00002 α β (hi.trans (by decide:6≤7)),SevenTen.expand00003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00023 α β (hi.trans (by decide:6≤7)),SevenTen.expand00022 α β (hi.trans (by decide:6≤7)),SevenTen.expand00011 α β (hi.trans (by decide:6≤7)),SevenTen.expand11111 α β (hi.trans (by decide:6≤7)),SevenTen.expand01111 α β (hi.trans (by decide:6≤7)),SevenTen.expand00013 α β (hi.trans (by decide:6≤7)),SevenTen.expand00111 α β (hi.trans (by decide:6≤7)),SevenTen.expand00122 α β (hi.trans (by decide:6≤7)),SevenTen.nbj6 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)) (dvd_mul_of_dvd_right hd5 _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnn0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he5:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 have hd5:z^(min m 5)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
  ((-1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  z^5*((1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
   (3)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
   (-12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
   (3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
   (-6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
   (1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  ((12)*z^3)*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
  rw[SevenTen.expand00002 α β (hi.trans (by decide:6≤7)),SevenTen.expand00022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _)) (dvd_mul_of_dvd_right hd5 _))
theorem nnn2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
  ((1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
  ((-2)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))):=by
  rw[SevenTen.expand000022 α β (hi.trans (by decide:6≤7)),SevenTen.na16 α β (hi.trans (by decide:6≤7)),SevenTen.expand000023 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _))
theorem nnn4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h5
 have hd5:z^(min m 9)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by rw[he5,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h3
 have hd3:z^(min m 9)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by rw[he3,map_zero];exact dvd_zero _
 have he1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  exact h1
 have hd1:z^(min m 9)∣T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by rw[he1,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=4320) Dp Dp)
 have eq:(4320:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
  ((-60)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((-81)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((210)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((-240)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
  ((-90)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) +
  ((540)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((-10)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) +
  ((-210)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((21)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-330)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((620)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((201)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((-660)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  ((60)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  z^9*((-48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
   (39)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (29)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
  ((-1440)*z^5)*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  ((-5760)*z^5)*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  ((10)*z^5)*T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
  rw[SevenTen.expand000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand000023 α β (hi.trans (by decide:6≤7)),SevenTen.expand000122 α β (hi.trans (by decide:6≤7)),SevenTen.expand000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand001111 α β (hi.trans (by decide:6≤7)),SevenTen.expand011111 α β (hi.trans (by decide:6≤7)),SevenTen.expand000113 α β (hi.trans (by decide:6≤7)),SevenTen.expand000111 α β (hi.trans (by decide:6≤7)),SevenTen.expand000001 α β (hi.trans (by decide:6≤7)),SevenTen.expand000011 α β (hi.trans (by decide:6≤7)),SevenTen.na5T α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)) (dvd_mul_of_dvd_right hd5 _)) (dvd_mul_of_dvd_right hd3 _)) (dvd_mul_of_dvd_right hd1 _))
theorem nnn3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he5:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h5
 have hd5:z^(min m 6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have eq:(180:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
  ((-6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((6)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  z^6*((-5)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
   (-20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
   (-60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
   (-30)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
   (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
   (-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
   (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
  ((120)*z^4)*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
  rw[SevenTen.expand000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand000022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _)) (dvd_mul_of_dvd_right hd5 _))
theorem nno3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-2)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^2*T (pd 3 (pd 3 H))) =
  ((1)*z^2)*(pd 2 (pd 2 (T H))) +
  ((1)*z^0)*(pd 3 (pd 3 (T H))) +
  ((-2)*z^1)*(pd 2 (pd 3 (T H))):=by
  rw[SevenTen.expand22 α β (hi.trans (by decide:6≤7)),SevenTen.na5W α β (hi.trans (by decide:6≤7)),SevenTen.expand23 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 h₀)) _) (dvd_mul_of_dvd_right (partial_local 3 (partial_local 3 h₀)) _)) (dvd_mul_of_dvd_right (partial_local 2 (partial_local 3 h₀)) _))
end LineEight
end Triple
end Aster71.Contact
end
end
section
noncomputable section
namespace Aster71.Contact
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nni9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=90) Dp Dp)
 have eq:(90:Form k)*(z^8*T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) =
  ((30)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-45)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H)))))))) +
  ((30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H)))))))) +
  ((-36)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  ((-10)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))))) +
  z^9*((-360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
   (25)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
   (-1080)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
   (-300)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
   (100)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (-2160)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
   (720)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
   (-504)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
   (-240)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
   (120)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (36)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
   (-210)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
   (76)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (31)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[SevenTen.nb3q α β (hi.trans (by decide:6≤7)),SevenTen.nbj0 α β (hi.trans (by decide:6≤7)),SevenTen.nbj1 α β (hi.trans (by decide:6≤7)),SevenTen.nb3r α β (hi.trans (by decide:6≤7)),SevenTen.na5S α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnj0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=30) Dp Dp)
 have eq:(30:Form k)*(z^8*T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) =
  ((4)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((8)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((-11)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((3)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-12)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))))) +
  z^9*((12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
   (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-480)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
   (-102)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
   (120)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
   (-240)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
   (72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (12)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
   (116)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
   (30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
   (52)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (8)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[SevenTen.naU9 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000023 α β (hi.trans (by decide:6≤7)),SevenTen.naQ4 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000013 α β (hi.trans (by decide:6≤7)),SevenTen.na5P α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnk1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have hd1:z^(min m 9)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by rw[he1,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=2160) Dp Dp)
 have eq:(2160:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) =
  ((9)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((-33)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))))) +
  ((9)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((6)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((20)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))))) +
  ((84)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-60)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  z^9*((-20)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
   (-270)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
   (-50)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (-360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
   (-360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
   (-198)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
   (-39)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (-144)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
   (-14)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  ((90)*z^7)*T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
  rw[SevenTen.expand0000013 α β (hi.trans (by decide:6≤7)),SevenTen.na5Q α β (hi.trans (by decide:6≤7)),SevenTen.na24 α β (hi.trans (by decide:6≤7)),SevenTen.nbj5 α β (hi.trans (by decide:6≤7)),SevenTen.na5S α β (hi.trans (by decide:6≤7)),SevenTen.na22 α β (hi.trans (by decide:6≤7)),SevenTen.nbj2 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000022 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)) (dvd_mul_of_dvd_right hd1 _))
theorem nnk2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h1
 have hd1:z^(min m 9)∣T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by rw[he1,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=20160) Dp Dp)
 have eq:(20160:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
  ((-32)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-16)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((224)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((39)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((112)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-160)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  ((140)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-140)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  z^9*((-770)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-504)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
   (-1736)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-1120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
   (-1344)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (112)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
   (-1680)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (-384)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
   (216)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
   (-816)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (-167)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
  ((840)*z^7)*T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
  rw[SevenTen.expand00000001 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000023 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000000 α β (hi.trans (by decide:6≤7)),SevenTen.naU8 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand00001111 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)) (dvd_mul_of_dvd_right hd1 _))
theorem ndA8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have hd1:z^(min m 9)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by rw[he1,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 have hd3:z^(min m 9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=10080) Dp Dp)
 have eq:(10080:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) =
  ((18)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((-322)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((-420)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((280)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  ((-525)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-210)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((798)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((840)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-84)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((-525)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-280)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  ((420)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
  z^9*((70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (252)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
   (42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (-42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
   (10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  ((1050)*z^6)*T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) +
  ((-15120)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
  rw[SevenTen.expand0000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000002 α β (hi.trans (by decide:6≤7)),SevenTen.na5R α β (hi.trans (by decide:6≤7)),SevenTen.na24 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand0001111 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000001 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000111 α β (hi.trans (by decide:6≤7)),SevenTen.nb3o α β (hi.trans (by decide:6≤7)),SevenTen.nb3n α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)) (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnl0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) =
  ((-28)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((-4)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((-3)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((20)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  z^9*((70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (168)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (48)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
   (80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[SevenTen.expand00000023 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000002 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nnl7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  exact h5
 have hd5:z^(min m 9)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) =
  ((2)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_mul_of_dvd_right hd5 _)
theorem nnl8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 have hd5:z^(min m 9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) =
  ((2)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_mul_of_dvd_right hd5 _)
theorem nni2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  exact h5
 have hd5:z^(min m 9)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by rw[he5,map_zero];exact dvd_zero _
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have hd1:z^(min m 9)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by rw[he1,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 have hd3:z^(min m 9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=3024) Dp Dp)
 have eq:(3024:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
  ((-14)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((84)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((-168)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  ((-105)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-42)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((6)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((210)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((-28)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((140)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-105)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  z^9*((70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
   (126)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
   (84)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (22)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  ((-1680)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  ((210)*z^6)*T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) +
  ((-5040)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
  rw[SevenTen.expand0000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000022 α β (hi.trans (by decide:6≤7)),SevenTen.na22 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000111 α β (hi.trans (by decide:6≤7)),SevenTen.na24 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000001 α β (hi.trans (by decide:6≤7)),SevenTen.expand0001111 α β (hi.trans (by decide:6≤7)),SevenTen.na5R α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)) (dvd_mul_of_dvd_right hd5 _)) (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd3 _))
theorem nni1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  exact h5
 have hd5:z^(min m 7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) Dp Dp)
 have eq:(756:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
  ((-28)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  ((21)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((21)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((1)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  z^7*((-35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
   (-105)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (-252)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
   (-126)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (-84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
   (-70)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (-15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  ((840)*z^5)*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
  rw[SevenTen.expand0000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000000 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _)) (dvd_mul_of_dvd_right hd5 _))
theorem nni4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have eq:(1008:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
  ((28)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
  ((16)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((-3)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((-56)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  z^9*((70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (168)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[SevenTen.expand00000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000023 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nni3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 have hd5:z^(min m 8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have eq:(1008:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
  ((28)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
  ((24)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((3)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((-40)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  z^8*((-70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-336)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (-168)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (-96)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
   (-80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (-15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
  ((1680)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
  rw[SevenTen.expand00000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000002 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)) (dvd_mul_of_dvd_right hd5 _))
theorem nno5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^9*T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) =
  ((2)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((15)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (pd 3 (T H)))))))) +
  ((15)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-45)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H)))))))) +
  ((-12)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  z^10*((-12)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
   (-360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
   (-240)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
   (-540)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
   (-420)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
   (80)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (-720)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
   (120)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
   (-288)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
   (-240)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
   (135)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (-18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
   (-90)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
   (90)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (25)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[SevenTen.expand0000003 α β (hi.trans (by decide:6≤7)),SevenTen.nm89 α β (hi.trans (by decide:6≤7)),SevenTen.nb3q α β (hi.trans (by decide:6≤7)),SevenTen.nbj0 α β (hi.trans (by decide:6≤7)),SevenTen.nb3r α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nno6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^9*T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) =
  ((2)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((10)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-9)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))))) +
  ((6)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H))))))))) +
  ((-2)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))))) +
  ((-6)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) +
  z^10*((-7)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-180)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
   (-5)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-720)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
   (-324)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
   (-120)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
   (10)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
   (-360)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
   (-108)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (30)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
   (16)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (42)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
   (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[SevenTen.naQ4 α β (hi.trans (by decide:6≤7)),SevenTen.naU9 α β (hi.trans (by decide:6≤7)),SevenTen.nm86 α β (hi.trans (by decide:6≤7)),SevenTen.nm87 α β (hi.trans (by decide:6≤7)),SevenTen.nb3k α β (hi.trans (by decide:6≤7)),SevenTen.nm9b α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnp9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 have hd1:z^(min m 10)∣T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by rw[he1,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have eq:(720:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) =
  ((-24)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-60)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((75)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H)))))))) +
  ((45)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H)))))))) +
  ((-2)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((30)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))))) +
  ((-10)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))))) +
  ((-18)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  z^10*((-95)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
   (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
   (-280)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
   (-180)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
   (192)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
   (-375)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (-72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
   (42)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
   (-254)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (-66)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  ((2)*z^8)*T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
  rw[SevenTen.nbj5 α β (hi.trans (by decide:6≤7)),SevenTen.nbj2 α β (hi.trans (by decide:6≤7)),SevenTen.nb3q α β (hi.trans (by decide:6≤7)),SevenTen.nbj1 α β (hi.trans (by decide:6≤7)),SevenTen.nbj0 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000003 α β (hi.trans (by decide:6≤7)),SevenTen.na5Q α β (hi.trans (by decide:6≤7)),SevenTen.na5S α β (hi.trans (by decide:6≤7)),SevenTen.na22 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)) (dvd_mul_of_dvd_right hd1 _))
theorem nnq0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have hd1:z^(min m 10)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by rw[he1,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=5040) Dp Dp)
 have eq:(5040:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
  ((-21)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-49)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((38)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((42)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((84)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((-42)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-60)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  ((18)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  z^10*((-70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-630)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
   (-98)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-840)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
   (-504)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (-252)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
   (-42)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (-144)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
   (78)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
   (-14)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
  ((14)*z^8)*T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
  rw[SevenTen.expand00000013 α β (hi.trans (by decide:6≤7)),SevenTen.naQ4 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.naU9 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000023 α β (hi.trans (by decide:6≤7)),SevenTen.naU8 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000001 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)) (dvd_mul_of_dvd_right hd1 _))
theorem nnr0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have eq:(180:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) =
  ((-9)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))))) +
  ((-15)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H)))))))) +
  ((5)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))))) +
  ((9)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  z^10*((10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
   (40)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (90)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
   (60)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
   (40)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[SevenTen.na5Q α β (hi.trans (by decide:6≤7)),SevenTen.nbj1 α β (hi.trans (by decide:6≤7)),SevenTen.na5S α β (hi.trans (by decide:6≤7)),SevenTen.na22 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnr1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have eq:(210:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) =
  ((-5)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((7)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((-7)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((5)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  z^10*((42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))):=by
  rw[SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.naQ4 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000023 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000002 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnn5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h5
 have hd5:z^(min m 10)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by rw[he5,map_zero];exact dvd_zero _
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 have hd1:z^(min m 10)∣T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by rw[he1,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 have hd3:z^(min m 10)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=12096) Dp Dp)
 have eq:(12096:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
  ((-140)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  ((-329)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((546)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((-672)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  ((-2100)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
  ((-34)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((21)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((1764)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((665)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((1820)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-1050)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((140)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  ((-490)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-210)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
  z^10*((63)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (-112)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
   (140)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (69)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  ((-6720)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  ((42)*z^6)*T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) +
  ((-20160)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
  rw[SevenTen.expand0000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000022 α β (hi.trans (by decide:6≤7)),SevenTen.na22 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000011 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000000 α β (hi.trans (by decide:6≤7)),SevenTen.na24 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000001 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000111 α β (hi.trans (by decide:6≤7)),SevenTen.na5R α β (hi.trans (by decide:6≤7)),SevenTen.nb3o α β (hi.trans (by decide:6≤7)),SevenTen.expand0001111 α β (hi.trans (by decide:6≤7)),SevenTen.nb3n α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)) (dvd_mul_of_dvd_right hd5 _)) (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnn6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h5
 have hd5:z^(min m 7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) Dp Dp)
 have eq:(756:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
  ((-28)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  ((21)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((21)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((1)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  z^7*((-35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
   (-105)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
   (-252)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
   (-126)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
   (-84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
   (-70)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
   (-15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  ((840)*z^5)*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
  rw[SevenTen.expand0000002 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand0000000 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _)) (dvd_mul_of_dvd_right hd5 _))
theorem nnn7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h5
 have hd5:z^(min m 10)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by rw[he5,map_zero];exact dvd_zero _
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have hd1:z^(min m 10)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by rw[he1,map_zero];exact dvd_zero _
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h3
 have hd3:z^(min m 10)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by rw[he3,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2016) Dp Dp)
 have eq:(2016:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
  ((56)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
  ((-51)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((-112)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((-168)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((9)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((-63)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((252)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-15)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((210)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-126)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  z^10*((49)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
   (63)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
   (33)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
  ((-2520)*z^7)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  ((14)*z^7)*T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) +
  ((-5040)*z^7)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
  rw[SevenTen.expand00000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000023 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000111 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000000 α β (hi.trans (by decide:6≤7)),SevenTen.naU8 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000013 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000001 α β (hi.trans (by decide:6≤7)),SevenTen.expand00001111 α β (hi.trans (by decide:6≤7)),SevenTen.na0g α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  simp only[map_add,map_nsmul]
  all_goals try simp only[nsmul_eq_mul,Nat.cast_ofNat]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)) (dvd_mul_of_dvd_right hd5 _)) (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd3 _))
theorem nnn8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h5
 have hd5:z^(min m 8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by rw[he5,map_zero];exact dvd_zero _
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have eq:(1008:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
  ((28)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
  ((24)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((3)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((-40)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  z^8*((-70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
   (-336)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
   (-168)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
   (-96)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
   (-80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
   (-15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
  ((1680)*z^6)*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
  rw[SevenTen.expand00000022 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000003 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000000 α β (hi.trans (by decide:6≤7)),SevenTen.expand00000002 α β (hi.trans (by decide:6≤7))]
  try simp only[nac7 hi,nac8 hi,nad0 hi,nad2 hi,nac9 hi,nad1 hi,nad4 hi,nad3 hi,h222,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  all_goals ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)) (dvd_mul_of_dvd_right hd5 _))
end LineEight
end Triple
end Aster71.Contact
end
end
