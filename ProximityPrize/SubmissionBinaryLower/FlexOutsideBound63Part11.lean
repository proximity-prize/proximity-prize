import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63Part10

set_option linter.all false
set_option Elab.async false

section UnitFlexLowZero60
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}
theorem slopeTwo60 {A B D:L[X]} (src:h=C A*X^4+C B*X^2+C D)
  (thin:¬(X∣B∧X∣h.eval (C x))):
  ∃T:L[X],T.eval 0=x∧¬X^3∣h.eval T:=by
 by_cases bad:X^3∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dv=>thin ⟨?_,dvd_trans (dvd_pow_self _ (by decide)) bad⟩⟩
 rw[walk51 src] at dv
 have q:(X:L[X])^3∣B*X^2:=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3≤4)) A)).mp ((dvd_add_right bad).mp dv)
 rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
variable [Nonempty I] [Infinite L]
def lowMarker60 (d:ℕ) (A₂:L[X]) (h:BiPoly L) (x:L):ℝ:=
 if d=0∧X^2∣A₂∧X^4∣h.eval (C x) then (if X^3∣A₂ then 23 else 89/10) else 0
theorem lowMarkerNN60 (d:ℕ) (A₂:L[X]) (h:BiPoly L) (x:L):
 0≤lowMarker60 d A₂ h x:=by unfold lowMarker60;split_ifs<;>norm_num
theorem lowOne60 (r:Repair h B e P Q a p 1 0 0 0):
 lowScope60 h B e P Q a p 0≤lowCorePrice62 e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff cap pm (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 unfold lowScope60 lowCorePrice62
 by_cases he:e=13
 ·simp only[if_pos he,etaFlex60,zFlex60] at q ⊢;norm_num at q ⊢;linarith only[q]
 ·simp only[if_neg he,etaFlex60,zFlex60] at q ⊢;norm_num at q ⊢;linarith only[q]
theorem lowZero60 {k:ℕ} {W F:ℝ} {u:ℕ}
 (r:Repair h B e P Q a p w 0 c u) (hc:c≤2)
 (fan:fan54 P Q p k) (nk:k=1∨k=5∨k=3∨k=2)
 (route:Route54 h 4 P Q p w W)
 (fee:3*(etaFlex60 e)^2*((k:ℝ)/(k+1))+(6*etaFlex60 e-(c:ℝ))*W+4*u≤F):
 lowScope60 h B e P Q a p 0≤F:=by
 have cap (i:I):3*a i+0+c*p i≤capW a p 0 0 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) hc
  omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff54 cap pm fan nk route (etaFlex60 e) (zFlex60 e/Fintype.card I)
  (by unfold etaFlex60;split<;>linarith only[show (c:ℝ)≤2 by exact_mod_cast hc])
 norm_num[lowScope60] at q ⊢
 linarith only[q,fee]

theorem lowSimple66 (r:Repair h B e P Q a p 2 0 0 0)
 (fan:fan54 P Q p 5) (bd:∀i,p i=1→a i≤2):
 lowScope60 h B e P Q a p 0≤lowCorePrice62 e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have v:Inputs h B 4 e P Q a a (capW a p 0 0):=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 have q:=v.fanZero66 pm fan bd r.trial (c:=0) (V:=0) (fun i=>by simp) (by omega)
  (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 have k:3*(etaFlex60 e)^2*(5/6)+6*etaFlex60 e*(5/6*2)≤lowCorePrice62 e:=by
  unfold etaFlex60 lowCorePrice62;split_ifs<;>norm_num
 norm_num[lowScope60] at q ⊢
 linarith only[q,k]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitFlexLowZero60
