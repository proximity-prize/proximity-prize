import ProximityPrize.SubmissionBinaryLower.GridLimits72

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Grid72
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402SeedCoordinates
open B6402MixedDegree B6407TotalDegree B6407MixedTotal
local notation (priority := high) "X" => Polynomial.X
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {K:Type} [Field K]
local notation "BP" => BiPoly (Polynomial K)
local notation "CP" => ContactPoly (Polynomial K)
noncomputable section

abbrev Input (K:Type) (D W q T:ℕ) :=
 GridInput72 K (Slots D q T) 1048575 W 912 q (T-16800*q) 5179
abbrev Output (K:Type) (D W q T:ℕ) :=
 TotalSlots 1048575 (W+400*D) 912 q T 5179 → K

variable {W q T:ℕ}
def orig (D:ℕ) (u:Input K D W q T) : CP :=
 source q (T-16800*q) (B6407TotalDegree.extend 1048575 W 912 q (T-16800*q) 5179 u.1)
def combine (F:CP) (H:K[X][X]) (u:Input K H.natDegree W q T) : CP :=
 C (C H)^400*orig _ u + additional F H q T u.2

theorem limits [CharP K 2] (F:CP) (H:K[X][X]) (u:Input K H.natDegree W q T)
 (hw:5179*1048575≤W) (ht:21979*q≤T)
 (h:wdeg 1048575 F≤5660000) (g:mixed q F≤42*q) (t:totalDegree F≤5)
 (cap:∀i,(H.coeff i).natDegree≤42*q) :
 Limits (combine F H u) 1048575 (W+400*H.natDegree) 912 q T 5179:=by
 have hg:Limits (orig _ u) 1048575 W 912 q (T-16800*q) 5179:=by
  obtain ⟨_,a,b,c⟩:=source_bounds (by decide : 0<1048575)
    (B6407TotalDegree.extend 1048575 W 912 q (T-16800*q) 5179 u.1)
  exact ⟨a,b,c,total_source (by decide) u.1⟩
 exact ((((limH H cap).pow 400).mul hg).mono (by omega) (by decide) (by omega) (by decide)).add
    (limAdditional F H u.2 hw ht h g t)

theorem deriv_combine [CharP K 2] (F:CP) (H:K[X][X]) (u:Input K H.natDegree W q T) :
 contactDeriv (combine F H u)=0:=by
 have hg:contactDeriv (orig _ u)=0:=(source_bounds (by decide : 0<1048575)
    (B6407TotalDegree.extend 1048575 W 912 q (T-16800*q) 5179 u.1)).1
 have he (P:CP):contactDeriv (P^400)=0:=by
  rw[show 400=2*200 by rfl,pow_mul]
  exact contactDeriv_pow _ _ (contactDeriv_sq P)
 unfold combine
 rw[contactDeriv_add,contactDeriv_mul,deriv_additional,he,hg]
 simp

def lift72 (F:CP) (H:K[X][X]) (W q T:ℕ) :
 Input K H.natDegree W q T →ₗ[K] Output K H.natDegree W q T where
 toFun u:=B6407TotalDegree.restrict 1048575 (W+400*H.natDegree) 912 q T 5179
    (B6402QuotientSpace.read 1048575 (W+400*H.natDegree) 912 q T (combine F H u))
 map_add' u v:=by
  have eq:combine F H (u+v)=combine F H u+combine F H v:=by
   simp only [combine,orig,additional,Prod.fst_add,Prod.snd_add,map_add,source_add,blade_add,mul_add,add_mul]
   abel
  rw[eq,←map_add]
  congr 1
 map_smul' a u:=by
  have eq:combine F H (a • u)=cC (C a)*combine F H u:=by
   simp only [combine,orig,additional,Prod.smul_fst,Prod.smul_snd,map_smul,source_smul,blade_smul,cC,map_mul]
   ring
  rw[eq,RingHom.id_apply,←map_smul]
  congr 1
  funext j
  simp[B6402QuotientSpace.read,coord,cC,coeff_C_mul]

theorem lift_eq [CharP K 2] (F:CP) (H:K[X][X]) (u:Input K H.natDegree W q T)
 (hw:5179*1048575≤W) (ht:21979*q≤T) (h:wdeg 1048575 F≤5660000) (g:mixed q F≤42*q)
 (t:totalDegree F≤5) (cap:∀i,(H.coeff i).natDegree≤42*q) :
 source q T (B6407TotalDegree.extend 1048575 (W+400*H.natDegree) 912 q T 5179
   (lift72 F H W q T u))=combine F H u:=by
 have l:=limits F H u hw ht h g t cap
 obtain ⟨v,hv⟩:=span_total (by decide) _ (deriv_combine F H u) l.slope l.weight l.seed l.total
 unfold lift72
 simp only [LinearMap.coe_mk,AddHom.coe_mk]
 rw[←hv,B6402QuotientSpace.read_source (by decide),restrict_extend]

theorem rel_prime (F:CP) (H:K[X][X]) (hf:Irreducible F) (s:F.natDegree=1)
 (div:C H∣F.coeff 1):IsRelPrime (C H) (F.coeff 0):=by
 intro d hd h0
 have D:(C d:CP)∣F:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  by_cases a:i=0
  ·rwa [a]
  by_cases b:i=1
  ·rw[b];exact hd.trans div
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  exact dvd_zero _
 obtain ⟨p,hp⟩:=D
 rcases hf.isUnit_or_isUnit hp with a|b
 ·exact Polynomial.isUnit_C.mp a
 ·have eq:=natDegree_eq_zero_of_isUnit b
  rw[hp,natDegree_mul (left_ne_zero_of_mul (hp ▸ hf.ne_zero)) b.ne_zero,natDegree_C,eq] at s
  omega

theorem res_extra [CharP K 2] (F G:CP) (B P:BP) (s r:ℕ):
 resultant F (C B^r*G+C (F.coeff 0)^r*(C P*X^s)) 1 s=
 B^r*resultant F G 1 s+(F.coeff 0)^(r+s)*P:=by
 rw[resultant_deg1_char2,resultant_deg1_char2]
 simp only [coeff_add,←map_pow,coeff_C_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
 congr 1
 rw[Finset.sum_eq_single s]
 ·simp [coeff_C_mul_X_pow,pow_add] <;> ring
 ·intro i hi ne
  simp [coeff_C_mul_X_pow,ne,Ne.symm ne]
 ·simp

private theorem isolate {a b c d:BP} (h:IsRelPrime a c) (e:a*b+c*d=0): a∣d:=by
 apply h.dvd_of_dvd_mul_left
 rw[eq_neg_of_add_eq_zero_right e]
 exact dvd_neg.mpr (dvd_mul_right a b)

theorem proper [CharP K 2] (F:CP) (H:K[X][X]) (hn:H≠0) (hf:Irreducible F) (s:F.natDegree=1)
 (inv:contactDeriv F=0) (irr:Irreducible (liftCRat F)) (div:C H∣F.coeff 1)
 (u:Input K H.natDegree W q T) (outside:u∉LinearMap.range
  ((LinearMap.inl K _ (Slots H.natDegree q T→K)).comp (totalMultiples F 1048575 W 912 q (T-16800*q) 5179))) :
 resultant F (combine F H u) 1 912≠0:=by
 intro bad
 unfold combine additional at bad
 rw[res_extra] at bad
 have divP:(C H:BP)^400∣blade u.2:=by
  have hp:IsRelPrime ((C H:BP)^400) ((F.coeff 0)^(400+912)):=(rel_prime F H hf s div).pow_left.pow_right
  exact isolate hp bad
 have z:=blade_disjoint u.2 H hn 400 (by omega) divP
 have bp:blade u.2=0:=by
  rw[z]
  simp [blade,term]
 rw[bp,mul_zero,add_zero] at bad
 have n:u.1∉LinearMap.range (totalMultiples F 1048575 W 912 q (T-16800*q) 5179):=by
  rintro ⟨v,hv⟩
  apply outside
  exact ⟨v,Prod.ext hv z.symm⟩
 have nz:=proper_total F 1048575 W 912 q (T-16800*q) 5179 (by decide) hf (by omega) inv irr u.1 n
 rw[s] at nz
 exact mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr hn)) nz bad
end
end ProximityPrize.SubmissionBinaryLower.Grid72
