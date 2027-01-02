-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart047
import ProximityPrize.SubmissionLower.LegacyPart068
import ProximityPrize.SubmissionLower.LegacyPart170
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace bd8.bd9
set_option autoImplicit false
open Polynomial MvPolynomial
open K1 (K)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy)
/-- Exchange averaging gives a smaller additive term as soon as ten factors are present. -/
def bec(m:ℕ):=if 10≤ m then 121000 else 140905
theorem gg3(m:ℕ):bec m≤140905:=by unfold bec;split<;>omega
abbrev myM:ℕ:=262144
def gf4(_T k:ℕ)(L0:dTg):ℕ:=
 (k-121239)*(L0.1-L0.2.1)+bec (L0.1-L0.2.1) +
  (let b:=min (k*L0.2.1)
    ((k+178276-2*121239)*(L0.2.1-L0.2.2.1)+2*140905+(k+178276) +
     k*min L0.2.1 L0.2.2.1)
   if L0.2.2.2=L0.2.1∧2*L0.2.2.1≤L0.2.1∧L0.2.1≤2*L0.2.2.1+1 then
    min b ((k+178276-2*121239)*(2*L0.2.2.1)+4*140905+k*(L0.2.1-2*L0.2.2.1))
   else b)
theorem rUJ{T k:ℕ}{s:dTg}:
  gf4 T k s≤(k-121239)*(s.1-s.2.1)+bec (s.1-s.2.1) +
   min (k*s.2.1) ((k+178276-2*121239)*(s.2.1-s.2.2.1)+2*140905+(k+178276) +
    k*min s.2.1 s.2.2.1):=by
 unfold gf4
 dsimp only
 split
 · exact Nat.add_le_add_left (min_le_left _ _) _
 exact le_rfl
theorem qq7{T k:ℕ}{s:dTg}:
  gf4 T k s≤(k-121239)*(s.1-s.2.1)+bec (s.1-s.2.1)+k*s.2.1:=
 rUJ.trans (Nat.add_le_add_left (min_le_left _ _) _)
theorem gg5{T k:ℕ}{s:dTg}:
  gf4 T k s≤(k-121239)*(s.1-s.2.1)+bec (s.1-s.2.1) +
   ((k+178276-2*121239)*(s.2.1-s.2.2.1)+2*140905+(k+178276) +
    k*min s.2.1 s.2.2.1):=
 rUJ.trans (Nat.add_le_add_left (min_le_right _ _) _)
theorem qq8{T k:ℕ}{s:dTg}
  (hs:s.2.2.2=s.2.1∧2*s.2.2.1≤ s.2.1∧s.2.1≤2*s.2.2.1+1):
  gf4 T k s≤(k-121239)*(s.1-s.2.1)+bec (s.1-s.2.1) +
   ((k+178276-2*121239)*(2*s.2.2.1)+4*140905+k*(s.2.1-2*s.2.2.1)):=by
 unfold gf4
 dsimp only
 rw[if_pos hs]
 exact Nat.add_le_add_left (min_le_right _ _) _
def dTi(T k:ℕ)(s:dTg):=(645*gf4 T k s+646)/647
theorem rUH(T k:ℕ)(s:dTg):
  645*gf4 T k s≤647*dTi T k s:=by
 unfold dTi
 omega
theorem qqO(T k:ℕ)(s:dTg):
  647*dTi T k s≤645*gf4 T k s+646:=by
 unfold dTi
 omega
theorem rUI(T k:ℕ)(s:dTg):dTi T k s≤gf4 T k s:=by
 have:=qqO T k s
 omega
def ge9(T k:ℕ)(L0:dTg):ℕ:=
 let lam:ℕ:=dTi T k L0
 let D:ℕ:=129*bb9
 let num:ℕ:=D-1000*lam
 max 89000 ((40000*D*(D+num)+num*num-1)/(num*num))
lemma myN(T k:ℕ)(L0:dTg)
  (heps:1000*dTi T k L0<129*bb9):
  let ε:ℚ:=1-(1000*(dTi T k L0:ℚ))/(129*(bb9:ℚ))
  (10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)≤(ge9 T k L0:ℚ):=by
 intro ε
 unfold ge9
 dsimp only
 set lam:=dTi T k L0
 set D:ℕ:=129*bb9
 set num:ℕ:=D-1000*lam
 have hnum_pos:0<num:=Nat.sub_pos_of_lt heps
 have hD_pos:(0:ℚ)<(D:ℚ):=by
  change (0:ℚ)<((129*2130706433:ℕ):ℚ)
  norm_num
 have hnum_q:(num:ℚ)=(D:ℚ)-1000*(lam:ℚ):=by
  have hle:1000*lam≤D:=le_of_lt heps
  have h1:((D-1000*lam:ℕ):ℚ)=(D:ℚ)-((1000*lam:ℕ):ℚ):=Nat.cast_sub hle
  simpa[num] using h1
 have hnum_pos_q:(0:ℚ)<(num:ℚ):=Nat.cast_pos.mpr hnum_pos
 have hε_eq:ε=(num:ℚ)/(D:ℚ):=by
  dsimp only[ε]
  rw[show(129*(bb9:ℚ))=(D:ℚ) by push_cast [D];ring]
  rw[hnum_q]
  field_simp [ne_of_gt hD_pos]
  rfl
 rw[Nat.cast_max,mul_max_of_nonneg _ _ (by norm_num:(0:ℚ)≤10000)]
 refine max_le_max (by norm_num) ?_
 have hrhs_eq:(10000:ℚ)*(4*(1+ε)/ε^2) =
   ((40000*D*(D+num):ℕ):ℚ)/((num*num:ℕ):ℚ):=by
  rw[hε_eq]
  push_cast
  field_simp [ne_of_gt hD_pos,ne_of_gt hnum_pos_q]
  ring
 rw[hrhs_eq]
 have hnn_pos:0<num*num:=Nat.mul_pos hnum_pos hnum_pos
 have hceil:40000*D*(D+num) ≤
   ((40000*D*(D+num)+num*num-1)/(num*num))*(num*num):=by
  have hdiv:=Nat.div_add_mod (40000*D*(D+num)+num*num-1) (num*num)
  have hmod:=Nat.mod_lt (40000*D*(D+num)+num*num-1) hnn_pos
  rw[mul_comm] at hdiv
  omega
 rw[div_le_iff₀ (Nat.cast_pos.mpr hnn_pos)]
 exact_mod_cast hceil
noncomputable section
structure ge8(T k:ℕ) (L0:dTg) (C:Ideal bdH):Prop where
 isPrime:C.IsPrime
 myG:geX L0
 myF:1≤L0.1
 eps_pos:1000*dTi T k L0<129*bb9
 myJ:∀f:Polynomial dVZ,f≠0 →
  Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f∉C
 myI:∀f:Polynomial dVZ,f≠0 →
  Polynomial.aeval (MvPolynomial.X (0:Fin 4)) f∉C
 myK:Module.Finite gdz (Poly3Z ⧸ C.map toPoly3Z)
 deg_pos:1≤Module.finrank gdz (Poly3Z ⧸ C.map toPoly3Z)
 myH:Module.finrank gdz (Poly3Z ⧸ C.map toPoly3Z)<bb9
 myL:
  ∃(s:Fin 3→dTg) (P:Fin 3→ Poly3Z),
   (∀i,geX (s i)) ∧
   (s 0).1+(s 1).1+(s 2).1≤L0.1+3 ∧
   (s 0).2.1+(s 1).2.1+(s 2).2.1≤L0.2.1+2 ∧
   (s 0).2.2.1+(s 1).2.2.1+(s 2).2.2.1≤L0.2.2.1+1 ∧
   (s 0).2.2.2+(s 1).2.2.2+(s 2).2.2.2≤L0.2.2.2+3 ∧
   (∀i, ∀m∈(P i).support,m∈gfk (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2) ∧
   (Ideal.span {P 0,P 1,P 2}).IsMinimalPrime (C.map toPoly3Z)
end
end bd8.bd9
