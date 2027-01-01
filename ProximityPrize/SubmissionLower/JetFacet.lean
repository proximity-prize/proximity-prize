import ProximityPrize.SubmissionLower.BevelPoint
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Derivation.Lie
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(Contact.entries a w w).filter (fun x=>tail x+q=t)
theorem row_split(a w q t:ℕ):
  (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card:=by
 have he:strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (tailView φ a w):=
 fun _ _ hrs=>Submodule.map_mono (tail_mono a w hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  tailView φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (tailView φ a w (t+1))=finrank E (tailView φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sum hp hh hb hu t
 have h₂:=tail_rank_sum hp hh hb hu (t+1)
 have he:=row_split a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 palette l (tailView φ a w t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (roof φ l a w):=fun _ _ ht=>palette_mono le_rfl (view_mono φ a w ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):roof φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite:Module.Finite E (roof φ l a w t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (roof φ l a w (t+1))=finrank E (roof φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]
end Aster71.Banner
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
def castJet(k:Type)[Field k]{E L:Type} [Field E][Field L][Algebra E L]
  [Algebra (Polynomial k) E](φ:MvPolynomial Coord E →ₐ[E] L):Form k →+* L:=
 φ.toRingHom.comp (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E))
def project(k:Type)[Field k]{E L:Type} [Field E][Field L][Algebra E L]
  [Algebra (Polynomial k) E](φ:MvPolynomial Coord E →ₐ[E] L):Labels k →+* Polynomial L:=
 Polynomial.mapRingHom (castJet k φ)
theorem project_coeff(P:Labels k)(φ:MvPolynomial Coord E →ₐ[E] L)(i:ℕ):
  (project k φ P).coeff i=φ (toE (P.coeff i)):=Polynomial.coeff_map (p:=P) (castJet k φ) i
theorem project_zero(hp:principal φ (toE H))(hh:Raw.Atom R H):
  project k φ P=0↔LC H∣P:=by
 rw[Polynomial.C_dvd_iff_dvd_coeff]
 constructor
 · intro he i
   rw[←Raw.local_dvd (E:=E) hh.prime hh.degree_pos,←hp,←project_coeff,he,Polynomial.coeff_zero]
 intro he
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[project_coeff,Polynomial.coeff_zero,hp,Raw.local_dvd hh.prime hh.degree_pos]
 exact he i
theorem project_constant(φ:MvPolynomial Coord E →ₐ[E] L)(A:Polynomial k):
  project k φ (LC (cc A))=algebraMap E (Polynomial L) (ν A):=by
 change (LC (cc A)).map (castJet k φ)=_
 rw[Polynomial.map_C,castJet,RingHom.comp_apply,MvPolynomial.map_C]
 exact congrArg Polynomial.C (φ.commutes (ν A))
theorem project_faithful(hp:principal φ (toE H))(hh:Raw.Atom R H):
  faithful H E (project k φ):=by
 intro t p A h
 rw[←project_zero hp hh,map_sum]
 refine Eq.trans (sum_congr rfl fun i _=> ?_) h
 rw[map_mul,project_constant,Algebra.smul_def]
theorem project_cap(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rack k l a w):
  project k φ P∈roof φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_mem.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_mem.mpr ⟨ha,hw,by rw[tail_eq];rw[ord_eq] at hw;omega⟩
end Aster71.Banner
end
end
/- AsterBannerInterpolate71 -/
section
/-! The complete dimension comparison for grid and translated-pole interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
open Raw
variable{bdr:ℕ→ℕ}
def towerSpace(φ:MvPolynomial Coord E →ₐ[E] L)(pin msg:ι→k)(μ:ι→ℕ)
  (H:Form k)(D:Polynomial k)(π:Labels k →ₗ[k] Labels k)
  (l a w d n r:ℕ):=
 fleet E (project k φ) (layer (archive pin msg μ H D π l a w d n) H l a w d n r)
structure Funding(b u L h l a w m e δ c:ℕ):Prop where
 meter:Meter b u a w m e δ
 large:w≤a
 small:w-u≤a-b
 labels:a≤l
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debit l a w b u (limitAt (131071+h) L m e) h δ c <
  credit l a w b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have h₁:=archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 exact sieve (project_faithful hφ hh) archive_le (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (physically_le (archive_le hP))) ht h₁
end Aster71.Banner
end
end
/- AsterBannerAt71 -/
section
/-! An evaluated label coefficient inherits physical height, all grid contacts, and its rationally reduced height. -/
set_option maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
variable{V:Submodule k (Form k)}
theorem label_power(z:k)(i j:ℕ):atLabel z i (LV^j)=
  cc (Polynomial.C ((Polynomial.taylor z (Polynomial.X^j)).coeff i)):=by
 let g:k →+* Form k:=(cc).comp Polynomial.C
 have h:=Polynomial.coeff_map (p:=Polynomial.taylor z (Polynomial.X^j)) g i
 rw[Polynomial.map_taylor,Polynomial.map_pow,Polynomial.map_X] at h
 exact h
theorem label_mem(hp:P∈palette l V)(z:k)(i:ℕ):atLabel z i P∈V:=by
 obtain⟨hd,hf⟩:=mem_palette.mp hp
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 refine Submodule.sum_mem _ fun j _=> ?_
 rw[label_mul,label_power,mul_comm,←inner_smul]
 exact Submodule.smul_mem _ _ (hf j)
theorem label_height(hp:P∈retain H l a w d n r)(z:k)(i:ℕ):
  ∃A:Polynomial k,A≠0∧ ∃G∈physical k a w w d (A.natDegree+n-r),
   H∣cc A*atLabel z i P-G:=by
 obtain⟨A,hA,h₁⟩:=hp
 obtain⟨Q,hQ,F,hF⟩:=in_ceiling.mp h₁
 have he:=congrArg (atLabel z i) hF
 rw[map_sub,label_mul,label_mul] at he
 exact⟨A,hA,_,label_mem hQ z i,_,he⟩
theorem label_grid(hp:P∈archive pin msg μ H D π l a w d n)(z:k)(i:ℕ):
  congruent pin msg μ H (atLabel z i P):=
 (in_reserve.mp (label_mem (in_archive.mp hp).1 z i)).2
theorem label_pole{T:Type} [CommRing T]{φ:Form k →+* T}
  {A:Axis k}{g₀:Polynomial k}{z:k}
  (hr:A.residue D z g₀)(ht:φ (cc D)∣φ (xx 0)-φ (cc g₀))
  (hp:P∈archive pin msg μ H D (A.swap l) l a w d n)(i:ℕ):
  ∃G,φ (cc D)^(a-i)∣φ (cc (A.determinant^l)*atLabel z i P-H*G):=by
 obtain⟨Q,hQ,hc⟩:=(in_archive.mp hp).2
 exact Axis.pull hr ht (physically_le (archive_le hp)) (in_rack.mp hQ).1 hc i
end Aster71.Banner
end
end
/- AsterSprigBound71 -/
section
/-! Signed degree bounds permit a negative offset after dividing by the hit locator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def Under(L:ℤ)(A:Polynomial k):=A≠0→(A.natDegree:ℤ)≤L
namespace Under
theorem zero(L:ℤ):Under L (0:Polynomial k):=fun h=>(h rfl).elim
theorem mono(hA:Under L A)(hh:L≤M):Under M A:=fun hn=>(hA hn).trans hh
theorem add(hA:Under L A)(hB:Under L B):Under L (A+B):=by
 by_cases ha:A=0
 · rwa[ha,zero_add]
 by_cases hb:B=0
 · rwa[hb,add_zero]
 intro _
 have hh:=Polynomial.natDegree_add_le A B
 have:=hA ha
 have:=hB hb
 omega
theorem neg(hA:Under L A):Under L (-A):=by
 intro hn
 rw[Polynomial.natDegree_neg]
 exact hA (neg_ne_zero.mp hn)
theorem mul(hA:Under L A)(hB:Under M B):Under (L+M) (A*B):=by
 intro hn
 obtain⟨ha,hb⟩:=mul_ne_zero_iff.mp hn
 rw[Polynomial.natDegree_mul ha hb,Nat.cast_add]
 exact add_le_add (hA ha) (hB hb)
theorem cancel(ha:A≠0)(h:Under L (A*B)):Under (L-A.natDegree) B:=by
 intro hb
 have he:=h (mul_ne_zero ha hb)
 rw[Polynomial.natDegree_mul ha hb] at he
 omega
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Polynomial k}
  (hh:∀i∈s,Under L (f i)):Under L (∑i∈s,f i):=by
 induction s using Finset.cons_induction with
 | empty=>rw[sum_empty];exact zero _
 | cons i s hi ih=>
  rw[sum_cons]
  simp only[forall_mem_cons] at hh
  exact hh.1.add (ih hh.2)
end Under
def Slope(g:ℕ)(L:ℤ)(F:Form k):=
 ∀x:Shape,Under (L+g*(x.degree:ℤ)) (F.coeff x)
theorem slope_nat:Slope g h F↔TiltBound g h F:=by
 constructor
 · intro he x
   by_cases hx:F.coeff x=0
   · rw[hx,Polynomial.natDegree_zero];exact Nat.zero_le _
   exact_mod_cast he x hx
 intro he x _
 exact_mod_cast he x
namespace Slope
theorem mono(hf:Slope g L F)(hh:L≤M):Slope g M F:=
 fun x=>(hf x).mono (add_le_add_left hh _)
theorem add(hf:Slope g L F)(ht:Slope g L G):Slope g L (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact(hf x).add (ht x)
theorem neg(hf:Slope g L F):Slope g L (-F):=by
 intro x
 rw[MvPolynomial.coeff_neg]
 exact(hf x).neg
theorem mul(hf:Slope g L F)(ht:Slope g M G):Slope g (L+M) (F*G):=by
 intro x
 rw[MvPolynomial.coeff_mul]
 apply Under.sum
 rintro ⟨i,j⟩ hij
 have he:i+j=x:=mem_antidiagonal.mp hij
 subst x
 rw[map_add,Nat.cast_add,mul_add]
 exact((hf i).mul (ht j)).mono (by omega)
theorem cancel(ha:A≠0)(hf:Slope g L (cc A*F)):
  Slope g (L-A.natDegree) F:=by
 intro x
 have hx:=hf x
 rw[MvPolynomial.coeff_C_mul] at hx
 exact(Under.cancel ha hx).mono (by omega)
theorem zero(g:ℕ)(L:ℤ):Slope g L (0:Form k):=by
 intro x
 rw[MvPolynomial.coeff_zero]
 exact Under.zero _
end Slope
end Aster71.Sprig
end
end
/- AsterSprigCorrection71 -/
section
/-! Finite polynomial correction for an implicit equation with normalized linear term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def Deep(n:ℕ)(F:Form k):=F∈idealOfVars Coord (Polynomial k)^n
theorem deep_iff:Deep n F↔ ∀x:Shape,x.degree<n→F.coeff x=0:=
 mem_pow_idealOfVars_iff' ..
theorem deep_one:Deep 1 F↔constantCoeff F=0:=by
 rw[deep_iff]
 constructor
 · intro he
   exact he 0 (by simp)
 intro he x hx
 have hz:x=0:=(Finsupp.degree_eq_zero_iff x).mp (by omega)
 subst x
 exact he
theorem Deep.mul(hF:Deep m F)(hG:Deep n G):Deep (m+n) (F*G):=by
 rw[Deep,pow_add]
 exact Ideal.mul_mem_mul hF hG
theorem Deep.right(hF:Deep n F)(G:Form k):Deep n (F*G):=
 Ideal.mul_mem_right _ _ hF
theorem Deep.left(hF:Deep n F)(G:Form k):Deep n (G*F):=
 Ideal.mul_mem_left _ _ hF
theorem Deep.cc(hF:Deep n F)(hn:0<n):constantCoeff F=0:=
 deep_iff.mp hF 0 (by simpa)
theorem Slope.sub(hF:Slope g L F)(hG:Slope g L G):Slope g L (F-G):=by
 rw[sub_eq_add_neg]
 exact hF.add hG.neg
theorem Slope.quad(hF:Slope g (-L) F)(hG:Slope g 0 G)
  (hH:Slope g L H)(hQ:Slope g (-L) Q):
  Slope g (-L) (F+G*Q+H*Q^2):=by
 rw[sq,←mul_assoc]
 refine(hF.add ((hG.mul hQ).mono (by omega))).add ?_
 exact((hH.mul hQ).mul hQ).mono (by omega)
theorem correct(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope g (-L) Q∧Deep (n+1) (F+G*Q+H*Q^2):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub (hF.quad hG hH hQ),?_⟩
  have hx:Deep 1 (1-G-2*H*Q+H*V):=by
   rw[deep_one]
   simp[hq,hg,hv]
  have he:F+G*(Q-V)+H*(Q-V)^2=V*(1-G-2*H*Q+H*V):=by unfold V;ring
  rw[he]
  exact h.mul hx
end Aster71.Sprig
end
end
/- AsterSprigDial71 -/
section
/-! Scale the perturbation parameters by a power of the normalized separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def dial(A:Polynomial k):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Coord=>cc A*xx i
theorem dial_var(A:Polynomial k)(i:Coord):dial A (xx i)=cc A*xx i:=aeval_X ..
theorem dial_mon(A:Polynomial k)(x:Shape)(P:Polynomial k):
  dial A (monomial x P)=monomial x (A^x.degree*P):=by
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (dial A),dial_var,mul_pow]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,map_pow,deg_eq]
 rw[show ∑i,x i=x 0+x 1+x 2+x 3 by simp[Fin.sum_univ_succ,add_assoc]]
 ring
theorem dial_coeff(A:Polynomial k)(F:Form k)(x:Shape):
  (dial A F).coeff x=A^x.degree*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [dial_mon,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
def shave(A:Polynomial k)(e c:ℕ)(F:Form k):=
 ∑x∈F.support,monomial x (A^(e*x.degree-c)*F.coeff x)
theorem shave_coeff(A:Polynomial k)(e c:ℕ)(F:Form k)(x:Shape):
  (shave A e c F).coeff x=A^(e*x.degree-c)*F.coeff x:=by
 rw[shave,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
theorem shave_origin(A:Polynomial k)(e c:ℕ)(F:Form k):
  constantCoeff (shave A e c F)=constantCoeff F:=by
 change (shave A e c F).coeff 0=F.coeff 0
 rw[shave_coeff,map_zero,mul_zero,Nat.zero_sub,pow_zero,one_mul]
theorem degree_cut(hc:c≤e)(hf:c=0∨constantCoeff F=0)(hx:F.coeff x≠0):
  c≤e*x.degree:=by
 rcases hf with rfl|hf
 · exact Nat.zero_le _
 have hh:x.degree≠0:=fun he=>hx (by rw[(Finsupp.degree_eq_zero_iff x).mp he];exact hf)
 exact hc.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh))
theorem shave_eq(A:Polynomial k)(hc:c≤e)(hf:c=0∨constantCoeff F=0):
  dial (A^e) F=cc (A^c)*shave A e c F:=by
 ext x:1
 rw[dial_coeff,MvPolynomial.coeff_C_mul,shave_coeff,←pow_mul,←mul_assoc,←pow_add]
 by_cases hx:F.coeff x=0
 · rw[hx,mul_zero,mul_zero]
 rw[Nat.add_sub_of_le (degree_cut hc hf hx)]
end Aster71.Sprig
end
end
/- AsterSprigRate71 -/
section
/-! The normalization saves exactly one separant on the linear term and e on the constant term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
theorem shave_rate(hA:A.natDegree≤δ)(hF:Slope g L F)
  (hc:c≤e)(hf:c=0∨constantCoeff F=0):
  Slope (g+e*δ) (L-(c:ℤ)*δ) (shave A e c F):=by
 intro x hx
 rw[shave_coeff] at hx ⊢
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp hx
 rw[Polynomial.natDegree_mul h₁ h₂,Polynomial.natDegree_pow,Nat.cast_add]
 have h₃:=Nat.mul_le_mul_left (e*x.degree-c) hA
 have h₄:=degree_cut hc hf h₂
 refine(add_le_add (Int.ofNat_le.mpr h₃) (hF x h₂)).trans ?_
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₄]
 apply le_of_eq
 ring
theorem dial_rate(hA:A.natDegree≤δ)(hF:Slope g L F)(e:ℕ):
  Slope (g+e*δ) L (dial (A^e) F):=by
 rw[shave_eq A (Nat.zero_le e) (Or.inl rfl),pow_zero,map_one,one_mul]
 simpa using shave_rate hA hF (Nat.zero_le e) (Or.inl rfl)
theorem origin_bound(hF:Slope g δ F):(constantCoeff F).natDegree≤δ:=by
 exact(slope_nat.mp hF 0).trans (by simp)
theorem normalize_linear(hG:Slope g δ G)(he:1≤e):
  ∃R:Form k,constantCoeff R=1∧Slope (g+e*δ) 0 R ∧
   dial (constantCoeff G^e) G=cc (constantCoeff G)*R:=by
 let A:=constantCoeff G
 have hA:=origin_bound hG
 have hc:Slope g δ (cc A):=slope_nat.mpr (TiltBound.const hA g)
 have h₀:constantCoeff (G-cc A)=0:=by simp[A]
 let T:=shave A e 1 (G-cc A)
 refine⟨1+T,?_,?_,?_⟩
 · rw[map_add,map_one,show constantCoeff T=_ from shave_origin ..,h₀,add_zero]
 · have h₁:Slope (g+e*δ) 0 (1:Form k):=by
    simpa using slope_nat.mpr (TiltBound.num (k:=k) (g+e*δ) 1)
   have h₂:=shave_rate hA (hG.sub hc) he (Or.inr h₀)
   exact h₁.add (by simpa[T,A] using h₂)
 have hx:=shave_eq A he (Or.inr h₀)
 rw[map_sub,algHom_C,algebraMap_eq,pow_one] at hx
 rw[mul_add,mul_one,add_comm]
 exact sub_eq_iff_eq_add.mp hx
end Aster71.Sprig
end
end
/- AsterSprigSolve71 -/
section
/-! Solve the scaled equation to arbitrary finite order at the full linear or quadratic rate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
theorem solve_mul(F G H Q:Form k)(A:Polynomial k)(he:e=0∧H=0∨e=1):
  cc (A^(e+1))*F+(cc A*G)*(cc (A^e)*Q)+H*(cc (A^e)*Q)^2 =
   cc (A^(e+1))*(F+G*Q+H*Q^2):=by
 rcases he with ⟨rfl,rfl⟩|rfl
 · simp;ring
 rw[map_pow,map_pow]
 ring
theorem solve_aux(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+e*δ) H)
  (he:e=0∧H=0∨e=1)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope (g+(e+1)*δ) (-(γ:ℤ)) Q ∧
   Deep (n+1) (dial (A^(e+1)) F+dial (A^(e+1)) G*Q+dial (A^(e+1)) H*Q^2):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ origin_bound hG
 let L':ℤ:=γ+e*δ
 let U:=shave A (e+1) (e+1) F
 have hu:constantCoeff U=0:=(shave_origin ..).trans hf
 have hU:Slope (g+(e+1)*δ) (-L') U:=by
  have hx:=shave_rate ha hF (le_rfl:e+1≤e+1) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=normalize_linear hG (show 1≤e+1 by omega)
 rw[←hA] at hy
 obtain⟨Q,hq,hQ,h⟩:=correct hu hv hU hV (dial_rate ha hH (e+1)) n
 refine⟨cc (A^e)*Q,by rw[map_mul,hq,mul_zero],?_,?_⟩
 · have hb:(A^e).natDegree≤e*δ:=by
    rw[Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left _ ha
   have hz:=slope_nat.mpr (TiltBound.const hb (g+(e+1)*δ))
   refine(hz.mul hQ).mono ?_
   unfold L'
   push_cast
   linarith
 have hh:e=0∧dial (A^(e+1)) H=0∨e=1:=by
  rcases he with ⟨he,hz⟩|he
  · exact Or.inl ⟨he,by rw[hz,map_zero]⟩
  exact Or.inr he
 rw[shave_eq A (le_rfl:e+1≤e+1) (Or.inr hf),hy,solve_mul _ _ _ _ _ hh]
 exact h.left _
theorem solve(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (he:e=1∧H=0∨e=2)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope (g+e*δ) (-(γ:ℤ)) Q ∧
   Deep (n+1) (dial (A^e) F+dial (A^e) G*Q+dial (A^e) H*Q^2):=by
 rcases he with ⟨rfl,rfl⟩|rfl
 · exact solve_aux (e:=0) hF hf hG (Slope.zero _ _) (Or.inl ⟨rfl,rfl⟩) hA n
 exact solve_aux (e:=1) hF hf hG (by simpa using hH) (Or.inr rfl) hA n
end Aster71.Sprig
end
end
/- AsterSprigTaylor71 -/
section
/-! An exact second-order Taylor identity in the highest derivative. Twice the expression avoids divisions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def raise(v:Coord→Form k)(F:Form k):Coord→Form k:=
 ![v 0,v 1,v 2,v 3+F]
def bottom(x:Shape)(P:Polynomial k):=
 cc P*xx 0^x 0*xx 1^x 1*xx 2^x 2
theorem bottom_der(x:Shape)(P:Polynomial k):pderiv 3 (bottom x P)=0:=by
 simp[bottom,pderiv_X]
theorem bottom_fix(x:Shape)(P:Polynomial k)(v:Coord→Form k)(F:Form k):
  aeval (raise v F) (bottom x P)=aeval v (bottom x P):=by
 simp[bottom,raise]
theorem top_taylor(hF:pderiv 3 F=0)
  (v:Coord→Form k)(Q:Form k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤2):
  2*aeval (raise v Q) (F*xx 3^i)=2*aeval v (F*xx 3^i)+
   (2*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2:=by
 simp[raise] at hf
 interval_cases i<;>simp[sq,hF,raise,hf]<;>ring
theorem mono_taylor(x:Shape)(P:Polynomial k)(v:Coord→Form k)(Q:Form k)
  (hi:x 3≤2):
  2*aeval (raise v Q) (monomial x P)=2*aeval v (monomial x P)+
   (2*aeval v (pderiv 3 (monomial x P)))*Q+
   aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2:=by
 rw[mono_eq]
 exact top_taylor (bottom_der x P) v Q (bottom_fix x P v Q) hi
theorem quadratic(hh:Raw.index H≤8)(v:Coord→Form k)(Q:Form k):
  2*aeval (raise v Q) H=2*aeval v H+
   (2*aeval v (pderiv 3 H))*Q+
   aeval v (pderiv 3 (pderiv 3 H))*Q^2:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>mono_taylor x _ v Q ?_
 have h₀:ord x ≤8:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ord_eq] at h₀
 omega
theorem second_zero(hh:Raw.index H≤5):pderiv 3 (pderiv 3 H)=0:=by
 rw[H.as_sum,map_sum,map_sum]
 refine sum_eq_zero fun x hx=> ?_
 have h₀:ord x ≤5:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ord_eq] at h₀
 have he:x 3=0∨x 3=1:=by omega
 rw[mono_eq]
 change pderiv 3 (pderiv 3 (bottom x (H.coeff x)*xx 3^x 3))=0
 rcases he with he|he<;>simp[he,bottom_der]
end Aster71.Sprig
end
end
/- AsterSprigBundle71 -/
section
/-! A single polynomial recording all local contact orders at the designated hits. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
def bundle(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):=
 ∏i∈J,localX (pin i)^μ i
theorem bundle_monic(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):
  (bundle pin J μ).Monic:=
 Polynomial.monic_prod_of_monic _ _ fun _ _=>(Polynomial.monic_X_sub_C _).pow _
theorem bundle_degree(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):
  (bundle pin J μ).natDegree=∑i∈J,μ i:=by
 rw[bundle,Polynomial.natDegree_prod_of_monic _ _
  (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
 simp[localX,Polynomial.natDegree_pow]
theorem bundle_dvd(hi:Function.Injective pin)
  (hx:∀i∈J,localX (pin i)^μ i∣P):bundle pin J μ∣P:=
 prod_dvd_of_coprime (fun _ _ _ _ he=>
  (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right) hx
theorem bundle_form(hi:Function.Injective pin)
  (hx:∀i∈J,lineX (pin i)^μ i∣F):cc (bundle pin J μ)∣F:=by
 rw[C_dvd_iff_dvd_coeff]
 refine fun x=>bundle_dvd hi fun i hj=> ?_
 have he:=hx i hj
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
 exact he x
theorem local_factor{i:ι}(hi:i∈J):localX (pin i)∣locator pin J:=
 dvd_prod_of_mem _ hi
theorem locator_contact(hi:Function.Injective pin)
  (hf:∀i∈J,lineX (pin i)^(μ i-j)∣F):
  cc (bundle pin J μ)∣cc ((locator pin J)^j)*F:=by
 apply bundle_form hi
 intro i hj
 have hx:lineX (pin i)^j∣cc ((locator pin J)^j):=by
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (map_dvd cc (local_factor hj)) _
 have hd:=mul_dvd_mul hx (hf i hj)
 rw[←pow_add] at hd
 exact(pow_dvd_pow _ (by omega)).trans hd
theorem Slope.twice(hf:Slope g L F):Slope g L (2*F):=by
 rw[two_mul]
 exact hf.add hf
theorem strip_rate(hi:Function.Injective pin)
  (hf:∀i∈J,lineX (pin i)^(μ i-j)∣F)(hF:TiltBound g h F):
  ∃Q:Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*F ∧
   Slope g ((j:ℤ)*J.card+h-↑(∑i∈J,μ i)) Q:=by
 obtain⟨Q,hq⟩:=locator_contact hi hf
 refine⟨Q,hq.symm,?_⟩
 have hl:((locator pin J)^j).natDegree≤j*J.card:=by
  rw[Polynomial.natDegree_pow,locator_degree]
 have he:=slope_nat.mpr ((TiltBound.const hl g).mul hF)
 rw[hq] at he
 have hx:=Slope.cancel (bundle_monic ..).ne_zero he
 rwa[bundle_degree,Nat.cast_add,Nat.cast_mul] at hx
end Aster71.Sprig
end
end
/- AsterSprigHit71 -/
section
/-! Regular hit data and the constant term of the perturbed physical substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
theorem perturb_origin(P Z₀:Polynomial k)(i:Coord):
  constantCoeff (perturb P Z₀ i)=state P i:=by
 rw[perturb,Pi.add_apply,arc_eq]
 fin_cases i<;>simp
theorem trial_origin(P Z₀:Polynomial k)(F:Form k):
  constantCoeff (aeval (perturb P Z₀) F)=eval (state P) F:=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[aeval_C,algebraMap_eq,constantCoeff_C,eval_C]
 | add F G h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
 | mul_X F i ih=>rw[map_mul,map_mul,map_mul,ih,aeval_X,perturb_origin,eval_X]
theorem second_cost(h:pderiv 3 (pderiv 3 F)≠0)(d:ℕ):
  altitude d (pderiv 3 (pderiv 3 F))+2*d≤altitude d F:=by
 have h₁:=partial_height 3 h d
 have h₂:=partial_height 3 (show pderiv 3 F≠0 from fun he=>h (by rw[he,map_zero])) d
 omega
structure Hit(pin msg:ι→k) (J:Finset ι) (μ:ι→ℕ) (H:Form k)
  (P Z₀:Polynomial k)(d γ δ g:ℕ):Prop where
 inj:Function.Injective pin
 count:J.card=d+γ
 degree:P.natDegree≤d
 reach:Z₀.natDegree≤d+g
 hits:∀i∈J,P.eval (pin i)=msg i
 zero:∀i∈J,Z₀.eval (pin i)=0
 contact:∀i,Precision (pin i) (msg i) H (μ i)
 mass:(∑i∈J,μ i)+δ=altitude d H+γ
 vanish:eval (state P) H=0
 regular:eval (state P) (pderiv 3 H)≠0
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem cut(hf:∀i,lineX (pin i)^(μ i-j)∣tube (pin i) (msg i) F)
  (ht:F≠0→altitude d F+j*d≤altitude d H):
  ∃Q:Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*aeval (perturb P Z₀) F ∧
   Slope g ((δ:ℤ)-γ+j*γ) Q∧(F=0→Q=0):=by
 by_cases he:F=0
 · exact⟨0,by rw[he,map_zero,mul_zero,mul_zero],Slope.zero _ _,fun _=>rfl⟩
 have hx (i) (hi:i∈J):=perturb_pass (ctx.hits i hi) (ctx.zero i hi) (hf i)
 obtain⟨Q,hq,hQ⟩:=strip_rate ctx.inj hx (perturb_total ctx.degree ctx.reach le_rfl)
 refine⟨Q,hq,hQ.mono ?_,fun hz=>(he hz).elim⟩
 have hh:=ht he
 have hs:=ctx.mass
 rw[ctx.count,Nat.cast_add,mul_add]
 have hh':=Int.ofNat_le.mpr hh
 rw[Nat.cast_add,Nat.cast_mul] at hh'
 omega
end Hit
end Aster71.Sprig
end
end
/- AsterSprigNormalize71 -/
section
/-! The three normalized coefficients after factoring out every hit multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
theorem two_unit[CharP k 2130706433]{T:Type} [CommRing T](φ:Polynomial k →+* T):
  IsUnit (2:T):=
 isUnit_of_dvd_unit ⟨3,by norm_num⟩ (six_unit φ)
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem low:∃F:Form k,cc (bundle pin J μ)*F=2*aeval (perturb P Z₀) H ∧
  Slope g ((δ:ℤ)-γ) F∧constantCoeff F=0:=by
 obtain⟨F,hf,hF,_⟩:=ctx.cut (j:=0) (F:=H)
  (fun i=>(ctx.contact i).divides) (fun _=>by simp)
 rw[pow_zero,map_one,one_mul] at hf
 have hx:=congrArg constantCoeff hf
 rw[map_mul,constantCoeff_C,trial_origin,ctx.vanish] at hx
 have he:=(mul_eq_zero.mp hx).resolve_left (bundle_monic pin J μ).ne_zero
 exact⟨2*F,by rw[mul_left_comm,hf],by simpa using hF.twice,by rw[map_mul,he,mul_zero]⟩
theorem middle:∃G:Form k,cc (bundle pin J μ)*G=
  2*(cc (locator pin J)*aeval (perturb P Z₀) (pderiv 3 H)) ∧
  Slope g δ G∧constantCoeff G≠0:=by
 obtain⟨G,hg,hG,_⟩:=ctx.cut (j:=1) (F:=pderiv 3 H)
  (fun i=>partial_drop (ctx.contact i).divides)
  (fun hh=>by rw[one_mul];exact partial_height _ hh d)
 rw[pow_one] at hg
 have hx:=congrArg constantCoeff hg
 rw[map_mul,map_mul,constantCoeff_C,constantCoeff_C,trial_origin] at hx
 have he:constantCoeff G ≠0:=by
  intro hz
  rw[hz,mul_zero] at hx
  exact mul_ne_zero (locator_ne _ _) ctx.regular hx.symm
 refine⟨2*G,by rw[mul_left_comm,hg],?_,?_⟩
 · apply hG.twice.mono
   simp
 rw[map_mul,map_ofNat]
 exact mul_ne_zero (two_unit (RingHom.id (Polynomial k))).ne_zero he
theorem high:∃F:Form k,cc (bundle pin J μ)*F=
  cc ((locator pin J)^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)) ∧
  Slope g ((γ:ℤ)+δ) F∧(Raw.index H≤5→F=0):=by
 have hp (i:ι):lineX (pin i)^(μ i-2)∣tube (pin i) (msg i) (pderiv 3 (pderiv 3 H)):=by
  have hx:=partial_drop (partial_drop (ctx.contact i).divides)
  rw[Nat.sub_sub] at hx
  exact hx
 obtain⟨F,hf,hF,he⟩:=ctx.cut hp (fun hh=>second_cost hh d)
 exact⟨F,hf,hF.mono (by push_cast;omega),fun h=>he (second_zero h)⟩
end Hit
end Aster71.Sprig
end
end
/- AsterSprigScaled71 -/
section
/-! The corrected arc and the exact identity linking the normalized and unnormalized equations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
def motion(P Z₀ A:Polynomial k):Coord→Form k:=fun i=>dial A (perturb P Z₀ i)
def corrected(P Z₀ A W:Polynomial k)(Q:Form k):=
 raise (motion P Z₀ A) (cc W*Q)
theorem motion_eval(P Z₀ A:Polynomial k)(F:Form k):
  aeval (motion P Z₀ A) F=dial A (aeval (perturb P Z₀) F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[aeval_C,aeval_C,algebraMap_eq,algHom_C,algebraMap_eq]
 | add F G h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
 | mul_X F i ih=>rw[map_mul,map_mul,map_mul,ih,aeval_X,aeval_X];rfl
theorem cleared(hh:Raw.index H≤8)
  (hf:cc B*F=2*aeval (perturb P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
  (A:Polynomial k)(Q:Form k):
  2*aeval (corrected P Z₀ A W Q) H =
   cc B*(dial A F+dial A G*Q+dial A R*Q^2):=by
 have h₁:=congrArg (dial A) hf
 have h₂:=congrArg (dial A) hg
 have h₃:=congrArg (dial A) hr
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃
 rw[corrected,quadratic hh]
 simp only[motion_eval]
 rw[mul_add (cc B),mul_add (cc B),←mul_assoc (cc B),←mul_assoc (cc B),
  h₁,h₂,h₃]
 ring
theorem deep_two[CharP k 2130706433](hf:Deep n (2*F)):Deep n F:=by
 obtain⟨u,hu⟩:=(two_unit (cc)).exists_left_inv
 have hx:=hf.left u
 rwa[←mul_assoc,hu,one_mul] at hx
end Aster71.Sprig
end
end
/- AsterSprigLift71 -/
section
/-! At each regular hit set, a polynomial chart of arbitrary finite precision exists. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
structure Lift(P Z₀ W:Polynomial k) (H:Form k) (γ g p n:ℕ)
  (A:Polynomial k)(Q:Form k):Prop where
 ne:A≠0
 height:A.natDegree≤p
 zero:constantCoeff Q=0
 slope:Slope (g+p) (-(γ:ℤ)) Q
 depth:Deep (n+1) (aeval (corrected P Z₀ A W Q) H)
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem lift(hh:Raw.index H≤8)(he:e=1∧Raw.index H≤5∨e=2)(n:ℕ):
  ∃A Q,Lift P Z₀ (locator pin J) H γ g (e*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,hr₀⟩:=ctx.high
 have he':e=1∧R=0∨e=2:=he.imp_left fun h=>⟨h.1,hr₀ h.2⟩
 obtain⟨Q,hq,hQ,h⟩:=solve hF hf₀ hG hR he' rfl n
 refine⟨constantCoeff G^e,Q,pow_ne_zero _ hg₀,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (origin_bound hG)
 apply deep_two
 rw[cleared hh hf hg hr]
 exact h.left _
end Hit
theorem dial_tilt(hA:A.natDegree≤p)(hF:TiltBound g d F):TiltBound (g+p) d (dial A F):=by
 simpa using slope_nat.mp (dial_rate hA (slope_nat.mpr hF) 1)
theorem motion_height(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (ha:A.natDegree≤p)(i:Coord):TiltBound (g+p) d (motion P Z₀ A i):=
 dial_tilt ha (perturb_height hp hz i)
theorem Lift.height_top(hx:Lift P Z₀ W H γ g p n A Q)(hw:W.natDegree≤d+γ):
  TiltBound (g+p) d (cc W*Q):=by
 refine slope_nat.mp ?_
 have he:=(slope_nat.mpr (TiltBound.const hw (g+p))).mul hx.slope
 exact he.mono (by push_cast;omega)
theorem Lift.height_all(hx:Lift P Z₀ W H γ g p n A Q)(hp:P.natDegree≤d)
  (hz:Z₀.natDegree≤d+g)(hw:W.natDegree≤d+γ)(i:Coord):
  TiltBound (g+p) d (corrected P Z₀ A W Q i):=by
 have ht:=motion_height hp hz hx.height
 fin_cases i
 · exact ht 0
 · exact ht 1
 · exact ht 2
 · exact(ht 3).add (hx.height_top hw)
end Aster71.Sprig
end
end
/- AsterSprigTrial71 -/
section
/-! Trial substitution preserves the full grid chart and the pole residue. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
theorem raise_moves{v:Coord→Form k}(hv:moves (lineX α) (cc (Polynomial.C β)) v)
  (hf:lineX α∣F):moves (lineX α) (cc (Polynomial.C β)) (raise v F):=by
 have he:Contact.defect (lineX α) (cc (Polynomial.C β)) (raise v F)=
   Contact.defect (lineX α) (cc (Polynomial.C β)) v-(lineX α)^3*F:=by
  simp only[Contact.defect,raise,Matrix.cons_val]
  ring
 rw[moves,he]
 refine dvd_sub hv ?_
 rw[pow_succ]
 exact mul_dvd_mul_left _ hf
theorem motion_moves(hp:P.eval α=β)(hz:Z₀.eval α=0)(A:Polynomial k):
  moves (lineX α) (cc (Polynomial.C β)) (motion P Z₀ A):=by
 have hh:=(perturb_moves hp hz).map (dial A).toRingHom
 change moves (dial A (lineX α)) (dial A (cc (Polynomial.C β))) (motion P Z₀ A) at hh
 rwa[lineX,algHom_C,algHom_C,algebraMap_eq] at hh
theorem corrected_moves(hp:P.eval α=β)(hz:Z₀.eval α=0)
  (hw:localX α∣W)(A:Polynomial k)(Q:Form k):
  moves (lineX α) (cc (Polynomial.C β)) (corrected P Z₀ A W Q):=
 raise_moves (motion_moves hp hz A) (dvd_mul_of_dvd_left (map_dvd cc hw) _)
theorem corrected_pole(hd:D∣Z₀)(P A W:Polynomial k)(Q:Form k):
  cc D∣corrected P Z₀ A W Q 0-cc P:=by
 change cc D∣dial A (perturb P Z₀ 0)-cc P
 rw[perturb,Pi.add_apply,arc_eq]
 change cc D∣dial A (cc P+xx 0*cc Z₀)-cc P
 rw[map_add,map_mul,algHom_C,algHom_C,algebraMap_eq,add_sub_cancel_left]
 exact dvd_mul_of_dvd_right (map_dvd cc hd) _
theorem trial_total{v:Coord→Form k}(ht:∀i,TiltBound g d (v i))
  (hf:altitude d F≤h):TiltBound g h (aeval v F):=by
 rw[F.as_sum,map_sum]
 refine TiltBound.sum fun x hx=> ?_
 have he:=altitude_iff.mp hf x hx
 rw[deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
 rw[mono_eq]
 simp only[map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
 exact(((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he
end Aster71.Sprig
end
end
/- AsterSprigCoefficient71 -/
section
/-! Actual corrected coefficients inherit all local divisibilities and the reduced height at infinity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
theorem trial_eq(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)(G:Form k):
  (aeval v₀ (F-H*G)).coeff x=(aeval v₀ F).coeff x:=by
 rw[map_sub,map_mul,MvPolynomial.coeff_sub,
  deep_iff.mp (hh.right _) _ (Nat.lt_succ_of_le hx),sub_zero]
theorem trial_congruent(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (he:H∣F-G):(aeval v₀ F).coeff x=(aeval v₀ G).coeff x:=by
 obtain⟨Q,hQ⟩:=he
 rw[←trial_eq (F:=F) hh hx Q,←hQ,sub_sub_cancel]
theorem trial_height(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (ht:∀i,TiltBound g d (v₀ i))(hp:T∈retain H l a w d b r)
  (z:k)(i:ℕ)(he:(aeval v₀ (atLabel z i T)).coeff x≠0):
  ((aeval v₀ (atLabel z i T)).coeff x).natDegree+r<b+g*x.degree:=by
 obtain⟨A,hA,G,hG,hd⟩:=label_height hp z i
 have hg:=trial_congruent hh hx hd
 rw[map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hg
 have hG':G≠0:=fun hz=>mul_ne_zero hA he (hg.trans (by rw[hz,map_zero];rfl))
 obtain⟨y,hy⟩:=support_nonempty.mpr hG'
 have hp':=(Nat.zero_le _).trans_lt (phys_mem.mp hG _ hy).2
 have hh':=((physical_iff hp').mp hG).2
 have hh₁:=trial_total ht (F:=G) le_rfl x
 rw[←hg,Polynomial.natDegree_mul hA he] at hh₁
 omega
theorem trial_grid[CharP k 2130706433](hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hv:moves (lineX α) (cc (Polynomial.C β)) v₀)
  (hf:lineX α^m∣tube α β (F-H*G)):
  localX α^m∣(aeval v₀ F).coeff x:=by
 rw[←trial_eq (F:=F) hh hx G]
 have hd:lineX α^m∣aeval v₀ (F-H*G):=hv.passes cc hf
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hd
 exact hd x
theorem trial_pole(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hc:IsCoprime D A)(hd:cc D^m∣aeval v₀ (cc (A^l)*F-H*G)):
  D^m∣(aeval v₀ F).coeff x:=by
 rw[←map_pow,C_dvd_iff_dvd_coeff] at hd
 have hu:=hd x
 rw[trial_eq hh hx,map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hu
 exact hc.pow_left.pow_right.dvd_of_dvd_mul_left hu
end Aster71.Sprig
end
end
/- AsterSprigZero71 -/
section
/-! Direct root counting with the label loss and the separant slack included. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
theorem trial_roots(hd:D≠0)(hi:Function.Injective pin)
  (hs:∀i∈J,IsCoprime D (localX (pin i)))(hp:P≠0)
  (hh:∀i∈J,localX (pin i)^(μ i)∣P)(hr:D^m∣P):
  D.natDegree*m+(∑i∈J,μ i)≤P.natDegree:=by
 have hc:IsCoprime D (bundle pin J μ):=
  IsCoprime.prod_right fun i hi=>(hs i hi).pow_right
 have he:=hc.pow_left.mul_dvd hr (bundle_dvd hi hh)
 have ht:=Polynomial.natDegree_le_of_dvd he hp
 rwa[Polynomial.natDegree_mul (pow_ne_zero _ hd) (bundle_monic ..).ne_zero,
  Polynomial.natDegree_pow,mul_comm m,bundle_degree] at ht
theorem root_credit(L δ γ u N h b s x y:ℕ)
  (hs:s+δ=L+γ)(hb:b+e*(L+γ)=m*N+h*a)
  (hv:m*N≤y+e*s)(hf:h*(a-i)+y≤x)
  (ht:x+r<b+(g+u*δ)*j)(hj:g*j+h*i≤r)(hi:u*j≤e):False:=by
 rw[←hs,mul_add] at hb
 rw[add_mul,mul_right_comm u] at ht
 have h₁:=Nat.mul_le_mul_right δ hi
 have h₂:h*a≤h*(a-i)+h*i:=by
  rw[←mul_add]
  exact Nat.mul_le_mul_left h (by omega)
 omega
theorem pole_dvd(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hv:cc D∣v₀ 0-cc P)
  (hp:T∈archive pin msg μ H D (S.swap l) l a w d b)(i:ℕ):
  D^(a-i)∣(aeval v₀ (atLabel z i T)).coeff x:=by
 have he:(aeval v₀).toRingHom (cc D) ∣
   (aeval v₀).toRingHom (xx 0)-(aeval v₀).toRingHom (cc P):=by
  simpa only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,algebraMap_eq,aeval_X]
   using hv
 obtain⟨G,hG⟩:=label_pole hr he hp i
 apply trial_pole (G:=G) (l:=l) hh hx hc
 change (aeval v₀ (cc D))^(a-i)∣aeval v₀ _ at hG
 rwa[aeval_C,algebraMap_eq] at hG
end Aster71.Sprig
end
end
/- AsterSprigVanish71 -/
section
/-! Counting trial roots forces every coefficient in the indicated weighted triangle to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem cancel(hl:Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e):
  (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0:=by
 by_contra he
 have ht:=trial_height hl.depth hx
  (hl.height_all ctx.degree ctx.reach (by rw[locator_degree,ctx.count])) hp.2 z i he
 have hg:=label_grid hp.1 z i
 have hv:=pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp.1 i
 have hu (j) (hj:j∈J):localX (pin j)^(m-e*μ j) ∣
   (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact trial_grid hl.depth hx
   (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
 exact root_credit _ _ _ _ _ _ _ _ _ _ ctx.mass hb (sum_shortfall J μ e m)
  (trial_roots hd ctx.inj hs he hu hv) ht h₁ h₂
end Hit
end Aster71.Sprig
end
end
/- AsterSprigArrange71 -/
section
/-! Invert the scaled motion on the uncorrected chart, carrying vanishing to ordinary sample order. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Z₀:Polynomial k}{y₀ y₁:Coord→MvPolynomial Coord E}
 {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
 {u₀:MvPolynomial Coord E}{Φ:Type} [Field Φ]
 {φ:MvPolynomial Coord E →+* Φ}
theorem reverse_dial(hy:∀i,CE (ν A)*y₁ i=y₀ i)(F:Form k):
  aeval y₁ (toE (dial A F))=aeval y₀ (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[algHom_C,algebraMap_eq,map_C,aeval_C,aeval_C]
 | add F G h₁ h₂=>simp only[map_add,h₁,h₂]
 | mul_X F i ih=>
  simp only[map_mul,ih,dial_var,map_C,map_X,aeval_C,algebraMap_eq,aeval_X,hy]
theorem reverse_motion[CharP k 2130706433](hz:Z₀≠0)(ha:A≠0)(P:Polynomial k):
  ∃ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E,
   (∀n F,Deep n F→ψ (toE F)∈thick (point E P) n) ∧
   (∀i,ψ (toE (motion P Z₀ A i))=XE i):=by
 obtain⟨y,hy,he⟩:=Contact.inverse (E:=E) hz
 let t (i:Coord):=CE (ν A)⁻¹*y i
 have hu (i):CE (ν A)*t i=y i:=by
  have h:ν A≠0:=(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr ha
  rw[show t i=_ from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,one_mul]
 refine⟨(around (-point E P)).comp (aeval t),?_,?_⟩
 · intro n F hf
   change around (point E P) (around (-point E P) (aeval t (toE F)))∈idealOfVars Coord E^n
   rw[around_around]
   refine map_origin (F:=aeval t)
    (fun i=>by rw[aeval_X];exact Ideal.mul_mem_left _ _ (hy i)) ?_
   rw[mem_pow_idealOfVars_iff']
   intro x hx
   rw[coeff_map,deep_iff.mp hf x hx,map_zero]
 intro i
 rw[AlgHom.comp_apply,motion,reverse_dial hu]
 have hi:=Contact.arrange (P:=P) y he (xx i)
 rw[aeval_X,map_X] at hi
 rw[hi]
 simpa using around_around (-point E P) (XE i)
end Aster71.Sprig
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def scaleLin(i:Coord):=i.val-1
def tailLin(x:Shape):=Finsupp.weight scaleLin x
theorem tail_eqLin(x:Shape):tailLin x=x 2+2*x 3:=by
 rw[tailLin,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scaleLin]
 omega
def widthLin(F:MvPolynomial Coord E):=weightedTotalDegree scaleLin F
def stripLin(a w r:ℕ):=(Contact.entries a w w).filter (fun x=>tailLin x<r)
def tailBoxLin(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(stripLin a w r):Set Shape)
theorem strip_memLin:x∈stripLin a w r↔x.degree≤a∧ord x≤w∧tailLin x<r:=by
 rw[stripLin,mem_filter,entry,ord_eq]
 omega
theorem tail_memLin:F∈tailBoxLin E a w r↔ ∀x∈F.support,x∈stripLin a w r:=
 mem_restrictSupport_iff E
theorem tail_monoLin(a w:ℕ):Monotone (tailBoxLin E a w):=by
 intro r s hrs F hF
 refine tail_memLin.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=strip_memLin.mp (tail_memLin.mp hF x hx)
 exact strip_memLin.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem tail_iffLin(hn:F≠0):F∈tailBoxLin E a w r↔
  F.totalDegree≤a∧idx F≤w∧widthLin F<r:=by
 rw[tail_memLin]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scaleLin y)
   refine⟨Finset.sup_le fun x hx=>(strip_memLin.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_memLin.mp (h x hx)).2.1,?_⟩
   rw[widthLin,weightedTotalDegree,hg]
   exact(strip_memLin.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact strip_memLin.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest scaleLin F _ hx).trans_lt hr⟩
instance tail_finite_spaceLin:Module.Finite E (tailBoxLin E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_sizeLin(E:Type)[Field E](a w r:ℕ):
  finrank E (tailBoxLin E a w r)=(stripLin a w r).card:=by
 rw[tailBoxLin,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.Banner
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTailLin(H:MvPolynomial Coord E)(a w r:ℕ):=
 tailBoxLin E (a-H.totalDegree) (w-idx H) (r-widthLin H)
def tailViewLin(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (tailBoxLin E a w r).map φ.toLinearMap
instance view_finiteLin:Module.Finite E (tailViewLin φ a w r):=by
 unfold tailViewLin
 infer_instance
theorem tail_productLin(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈tailBoxLin E a w r↔F∈residualTailLin H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iffLin (mul_ne_zero hh he),residualTailLin,tail_iffLin he,totalDegree_mul_of_isDomain hh he,
  idx,widthLin,weight_mul _ hh he,weight_mul _ hh he]
 unfold idx widthLin at *
 omega
theorem tail_kernelLin(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):tailBoxLin E a w r⊓LinearMap.ker φ.toLinearMap =
   (residualTailLin H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBoxLin E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_productLin hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_productLin hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sumLin(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (tailViewLin φ a w r)+(stripLin (a-H.totalDegree) (w-idx H) (r-widthLin H)).card =
   (stripLin a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBoxLin E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelLin hp hh hb hu,inj_map_dim _ hx,
  residualTailLin,tail_sizeLin,tail_sizeLin] at hg
 exact hg
end Aster71.Banner
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rowLin(a w q t:ℕ):=(Contact.entries a w w).filter (fun x=>tailLin x+q=t)
theorem row_splitLin(a w q t:ℕ):
  (stripLin a w (t+1-q)).card=(stripLin a w (t-q)).card+(rowLin a w q t).card:=by
 have he:stripLin a w (t+1-q)=stripLin a w (t-q) ∪ rowLin a w q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp[rowLin,stripLin,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_monoLin(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (tailViewLin φ a w):=
 fun _ _ hrs=>Submodule.map_mono (tail_monoLin a w hrs)
theorem view_startLin(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  tailViewLin φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iffLin he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def incrementLin(a w b u q t:ℕ):=(rowLin a w 0 t).card-(rowLin (a-b) (w-u) q t).card
theorem view_incrementLin(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (tailViewLin φ a w (t+1))=finrank E (tailViewLin φ a w t)+
   incrementLin a w H.totalDegree (idx H) (widthLin H) t ∧
  (rowLin (a-H.totalDegree) (w-idx H) (widthLin H) t).card≤(rowLin a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_monoLin φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sumLin hp hh hb hu t
 have h₂:=tail_rank_sumLin hp hh hb hu (t+1)
 have he:=row_splitLin a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_splitLin,he] at h₂
 unfold incrementLin
 omega
def roofLin(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 palette l (tailViewLin φ a w t)
theorem roof_monoLin(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (roofLin φ l a w):=fun _ _ ht=>palette_mono le_rfl (view_monoLin φ a w ht)
theorem roof_startLin(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):roofLin φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roofLin,view_startLin] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finiteLin:Module.Finite E (roofLin φ l a w t):=palette_finite
theorem roof_incrementLin(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (roofLin φ l a w (t+1))=finrank E (roofLin φ l a w t)+
   (l+1)*incrementLin a w H.totalDegree (idx H) (widthLin H) t:=by
 rw[roofLin,roofLin,palette_dim,palette_dim,(view_incrementLin hp hh hb hu t).1,mul_add]
end Aster71.Banner
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem project_capLin(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rack k l a w):
  project k φ P∈roofLin φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_memLin.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_memLin.mpr ⟨ha,hw,by rw[tail_eqLin];rw[ord_eq] at hw;omega⟩
end Aster71.Banner
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.LinearRows
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Contact Biv Koala73.Geometry.Halyard71
def tails(w t:ℕ):=(sheets w).filter (fun x=>x.2.1+2*x.2.2.1=t)
theorem slices(a w q t:ℕ):
  (Banner.rowLin a w q t).card =
   if q≤t then ∑x∈tails w (t-q),(a+1-prefixDegree x) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if Banner.tailLin x+q=t then 1 else 0
   have he:(Banner.rowLin a w q t).card= ∑x∈Contact.entries a w w,f x:=by
    simp[f,Banner.rowLin]
   rw[he,tails,sum_filter]
   refine sheet_transfer a w _ _ fun b c d s _=> ?_
   simp_rw [f,Banner.tail_eqLin]
   change ∑_∈range (a+1-(b+c+d)),(if c+2*d+q=t then 1 else 0) =
    (if c+2*d=t-q then a+1-(b+c+d) else 0)
   simp[show(c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
theorem descending{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
def length(w t:ℕ):=min (t/2+1) (w+t/2+1-2*t)
def rem(w t:ℕ):=w+t/2-2*t
def cut(t:ℕ):=t-t/2
def plot(w t:ℕ)(x:Σ _:ℕ,ℕ):Cell:=
 (x.2,t-2*(t/2-x.1),t/2-x.1,rem w t-x.1-x.2)
theorem tails_mem:(b,c,d,s)∈tails w t↔b+2*c+3*d+s=w∧c+2*d=t:=by
 rw[tails,mem_filter,sheet_mem]
theorem slices_sum(a w t:ℕ):
  ∑x∈tails w t,(a+1-prefixDegree x) =
   ∑i∈range (length w t), ∑j∈range (rem w t-i+1),(a+1-(j+cut t+i)):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>plot w t x) (fun y _=>⟨t/2-y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length,rem] at hij
   rw[plot,tails_mem]
   simp only[rem];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[tails_mem] at h
   simp only[mem_sigma,mem_range,length,rem];omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change (⟨t/2-(t/2-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show t/2-(t/2-i)=i by omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[tails_mem] at h
   simp only[plot,rem,Prod.mk.injEq,true_and];omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change a+1-(j+cut t+i)=a+1-(j+(t-2*(t/2-i))+(t/2-i))
   unfold cut;omega
def integrated(z h n:ℤ):=
 6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol(a w t:ℕ):=
 (integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) (length w t)/12).toNat
theorem families(ha:w≤a)(hn:n≤length w t):
  12*((∑i∈range n,∑j∈range (rem w t-i+1),(a+1-(j+cut t+i)):ℕ):ℤ) =
   integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) n:=by
 induction n with
 | zero=>simp[integrated]
 | succ n ih=>
  have hn':=hn
  unfold length at hn'
  have hm:rem w t+cut t≤a:=by unfold rem cut;omega
  have hr:n≤rem w t:=by unfold rem;omega
  have hf:2*∑j∈range (rem w t-n+1),(a+1-(j+cut t+n)) =
    (rem w t-n+1)*(2*(a-cut t)+2-rem w t-n):=by
   refine descending fun j hj=> ?_
   omega
  have hg:=congrArg (fun y:ℕ=>(y:ℤ)) hf
  simp only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
   Nat.cast_sub hr,Nat.cast_sub (by omega:n≤2*(a-cut t)+2-rem w t),
   Nat.cast_sub (by omega:rem w t≤2*(a-cut t)+2)] at hg
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
  unfold integrated
  linear_combination 6*hg
theorem volume(ha:w≤a)(t:ℕ):
  ∑x∈tails w t,(a+1-prefixDegree x)=vol a w t:=by
 rw[slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]
def count(a w b u q t:ℕ):=
 vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)
theorem count_eq(ha:w≤a)(ht:w-u≤a-b)(q t:ℕ):
  Banner.incrementLin a w b u q t=count a w b u q t:=by
 rw[Banner.incrementLin,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
  volume ht,count]
end Aster71.LinearRows
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterSprigSecant71 -/
section
/-! Divided differences in the last coordinate and the separant at a smooth sample. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Z₀:Polynomial k}{y₀ y₁:Coord→MvPolynomial Coord E}
 {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
 {u₀:MvPolynomial Coord E}{Φ:Type} [Field Φ]
 {φ:MvPolynomial Coord E →+* Φ}
variable{σ₀:Form k →+* MvPolynomial Coord E}
theorem secant(hc:∀a,σ₀ (cc a)=CE (ν a))(hu:eval (point E P) u₀=0)
  (ht:∀i,σ₀ (xx i)=XE i+toE (pderiv 3 (xx i))*u₀)(F:Form k):
  ∃U:MvPolynomial Coord E,σ₀ F=toE F+U*u₀ ∧
   eval (point E P) U=eval (point E P) (toE (pderiv 3 F)):=by
 induction F using MvPolynomial.induction_on with
 | C p=>exact⟨0,by simp[hc],by simp⟩
 | add F G h₁ h₂=>
  obtain⟨U,hU,eU⟩:=h₁
  obtain⟨V,hV,eV⟩:=h₂
  refine⟨U+V,?_,?_⟩
  · rw[map_add,map_add,hU,hV,add_mul,add_add_add_comm]
  simp only[map_add,eU,eV]
 | mul_X F i ih=>
  obtain⟨U,hU,eU⟩:=ih
  refine⟨U*XE i+σ₀ F*toE (pderiv 3 (xx i)),?_,?_⟩
  · rw[map_mul,map_mul,map_X,ht,hU]
    ring
  simp only[pderiv_mul,map_add,map_mul,map_X,eU,hU,hu,mul_zero,add_zero]
theorem transfer(hc:∀a,σ₀ (cc a)=CE (ν a))(hu:eval (point E P) u₀=0)
  (ht:∀i,σ₀ (xx i)=XE i+toE (pderiv 3 (xx i))*u₀)
  (hreg:eval (state P) (pderiv 3 H)≠0)(hφ:φ (toE H)=0)
  (hh:σ₀ H∈thick (point E P) n)(hf:σ₀ F∈thick (point E P) n):
  Near φ (point E P) n (toE F):=by
 obtain⟨U,hU,eU⟩:=secant hc hu ht H
 obtain⟨V,hV,_⟩:=secant hc hu ht F
 have hs:Near φ (point E P) n (U*u₀):=by
  rw[eq_sub_of_add_eq' hU.symm]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right hh) (Ideal.mem_sup_left (RingHom.mem_ker.mpr hφ))
 have hx:=hs.cancel (show eval (point E P) U≠0 by rw[eU];exact mt read_zero.mp hreg)
 rw[eq_sub_of_add_eq hV.symm]
 exact Ideal.sub_mem _ (Ideal.mem_sup_right hf) (Ideal.mul_mem_left _ _ hx)
end Aster71.Sprig
end
end
/- AsterSprigOrder71 -/
section
/-! Vanishing on the corrected chart becomes intrinsic order on the hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Z₀:Polynomial k}{y₀ y₁:Coord→MvPolynomial Coord E}
 {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
 {u₀:MvPolynomial Coord E}{Φ:Type} [Field Φ]
 {φ:MvPolynomial Coord E →+* Φ}
variable{δ ε γ:ℕ}
theorem Lift.local_order[CharP k 2130706433]
  (hl:Lift P Z₀ W H γ g p n A Q)(hz:Z₀≠0)
  (hreg:eval (state P) (pderiv 3 H)≠0)(hφ:φ (toE H)=0)
  (hf:Deep (n+1) (aeval (corrected P Z₀ A W Q) F)):
  Near φ (point E P) (n+1) (toE F):=by
 obtain⟨ψ,hψ,ht⟩:=reverse_motion (E:=E) hz hl.ne P
 let u₀:=ψ (toE (cc W*Q))
 let σ₀:Form k →+* MvPolynomial Coord E:=
  ψ.toRingHom.comp ((toE).comp (aeval (corrected P Z₀ A W Q)).toRingHom)
 have hu:u₀∈thick (point E P) 1:=
  hψ _ _ ((deep_one.mpr hl.zero).left _)
 rw[thick_one,aeval_eq_eval] at hu
 refine transfer (σ₀:=σ₀) ?_ hu ?_ hreg hφ (hψ _ _ hl.depth) (hψ _ _ hf)
 · intro a
   change ψ (toE (aeval (corrected P Z₀ A W Q) (cc a)))=_
   rw[aeval_C,algebraMap_eq,map_C,algHom_C,algebraMap_eq]
 intro i
 change ψ (toE (aeval (corrected P Z₀ A W Q) (xx i)))=_
 rw[aeval_X,corrected]
 fin_cases i<;>simp[raise,pderiv_X,ht,u₀]
end Aster71.Sprig
end
end
/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem here(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift hh he j
 refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.cancel hl hd hz' hs hc hr hp hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
end Hit
theorem label_coeff(φ:MvPolynomial Coord E →ₐ[E] Φ)(T:Labels k)(z:k)(i:ℕ):
  (Polynomial.taylor (algebraMap E Φ (ν (Polynomial.C z))) (project k φ T)).coeff i=
   φ (toE (atLabel z i T)):=by
 have h:castJet k φ (cc (Polynomial.C z))=algebraMap E Φ (ν (Polynomial.C z)):=by
  rw[castJet,RingHom.comp_apply,map_C]
  exact φ.commutes _
 rw[←h,label_eq]
 have hx:=(show((Polynomial.taylor (cc (Polynomial.C z)) T).map (castJet k φ)).coeff i =
  castJet k φ ((Polynomial.taylor (cc (Polynomial.C z)) T).coeff i)
   from Polynomial.coeff_map ..)
 rw[Polynomial.map_taylor] at hx
 exact hx
end Aster71.Sprig
end
end
/- AsterSprigTouch71 -/
section
/-! Subspace of label polynomials with one specified Taylor coefficient vanishing. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
def germ(φ:MvPolynomial Coord E →ₐ[E] Φ)(y:Coord→E)(n:ℕ):=
 ((thick y n).restrictScalars E).map φ.toLinearMap
def touch(φ:MvPolynomial Coord E →ₐ[E] Φ)(y:Coord→E)(ζ:Φ)(i n:ℕ):=
 (germ φ y n).comap (((Polynomial.lcoeff Φ i).comp (Polynomial.taylor ζ)).restrictScalars E)
theorem touch_iff:U∈touch φ y₀ ζ i n↔
  (Polynomial.taylor ζ U).coeff i∈germ φ y₀ n:=Iff.rfl
theorem germ_iff{u₀:MvPolynomial Coord E}:
  φ u₀∈germ φ y₀ n↔Near φ.toRingHom y₀ n u₀:=by
 constructor
 · rintro ⟨F,hF,h⟩
   exact near_of_equal (q:=F) (Eq.symm h) hF
 intro hu
 obtain⟨F,hF,G,hG,he⟩:=Submodule.mem_sup.mp hu
 refine⟨G,hG,?_⟩
 change φ F=0 at hF
 change φ G=φ u₀
 rw[←he,map_add,hF,zero_add]
end Aster71.Sprig
end
end
/- AsterSprigFleet71 -/
section
/-! Pass the local contact triangle to the full rational span used for dimension comparison. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem triangle(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
   touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rw[SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
 exact ctx.here hz hφ hh he hd hz' hs hc hr hT hb h₁ h₂
end Hit
end Aster71.Sprig
end
end
/- AsterPoolSmall71 -/
section
/-! Reduction of a product of coefficient spaces to coefficients of the product. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem times(h₁:S≤T)(h₂:U≤V):S*U≤T*V:=
 Submodule.mul_le.mpr fun _ ha _ hb=>Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
theorem times_pow(h:S≤T)(n:ℕ):S^n≤T^n:=by
 induction n with
 | zero=>rw[pow_zero,pow_zero]
 | succ n ih=>rw[pow_succ,pow_succ];exact times ih h
def Small(S T U:Submodule E Φ):=U≤S∧ ∃n:ℕ,U^n*S≤T*S^n
theorem Small.mono(ha:Small S T U)(hb:V≤U):Small S T V:=by
 obtain⟨ha,n,he⟩:=ha
 exact⟨hb.trans ha,n,(times (times_pow hb _) le_rfl).trans he⟩
theorem Small.refl(h:T≤S):Small S T T:=⟨h,1,by rw[pow_one,pow_one]⟩
theorem Small.square(hu:U≤S)(hv:Small S T V)(he:U^2≤V*S):
  Small S T U:=by
 obtain⟨_,n,hv⟩:=hv
 refine⟨hu,2*n,?_⟩
 rw[pow_mul,pow_mul,sq S,mul_pow]
 apply(times (times_pow he n) (le_refl S)).trans
 rw[mul_pow,mul_right_comm,←mul_assoc T]
 exact times hv le_rfl
theorem pair_power(ha:A≤S)(hb:B≤S)(m n:ℕ):
  (A⊔B)^(m+n)≤A^m*S^n⊔B^n*S^m:=by
 induction m generalizing n with
 | zero=>
  rw[zero_add,pow_zero,one_mul]
  exact(times_pow (sup_le ha hb) n).trans le_sup_left
 | succ m ih=>
  induction n with
  | zero=>
   rw[add_zero,pow_zero B,one_mul]
   exact(times_pow (sup_le ha hb) (m+1)).trans le_sup_right
  | succ n jh=>
   rw[←add_assoc,pow_succ (A⊔B),Submodule.mul_sup]
   apply sup_le
   · rw[show m+1+n=m+(n+1) by omega]
     refine(times (ih (n+1)) (le_refl A)).trans ?_
     rw[Submodule.sup_mul,pow_succ A,pow_succ S m,mul_right_comm (A^m),mul_assoc (B^(n+1))]
     exact sup_le_sup le_rfl (times le_rfl (times le_rfl ha))
   refine(times jh (le_refl B)).trans ?_
   rw[Submodule.sup_mul,pow_succ B,pow_succ S n,mul_right_comm (B^n),mul_assoc (A^(m+1))]
   exact sup_le_sup (times le_rfl (times le_rfl hb)) le_rfl
theorem Small.sup(ha:Small S T A)(hb:Small S T B):Small S T (A⊔B):=by
 obtain⟨ha,m,hm⟩:=ha
 obtain⟨hb,n,hn⟩:=hb
 refine⟨sup_le ha hb,m+n,(times (pair_power ha hb m n) (le_refl S)).trans ?_⟩
 rw[Submodule.sup_mul,pow_add S,mul_right_comm (A^m),mul_right_comm (B^n)]
 apply sup_le
 · rw[←mul_assoc T]
   exact times hm le_rfl
 rw[mul_comm (S^m),←mul_assoc T]
 exact times hn le_rfl
end Aster71.Pool
end
end
/- AsterPoolReduce71 -/
section
/-! Elementary rules for replacing coefficient spaces up to one fixed denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
def Reduces(S T:Submodule E Φ):=T≤S∧ ∃n:ℕ,S^(n+1)≤T*S^n
theorem fixed_power(h:S^(n+1)≤T*S^n)(k:ℕ):
  S^(n+k)≤T^k*S^n:=by
 induction k with
 | zero=>rw[add_zero,pow_zero,one_mul]
 | succ k ih=>
  rw[←add_assoc,pow_succ S]
  refine(times ih (le_refl S)).trans ?_
  rw[mul_assoc,←pow_succ,pow_succ T,mul_assoc]
  exact times le_rfl h
theorem fixed_gap(h:S^(n+1)≤T*S^n)(k:ℕ):
  S^(n+k+1)≤T*S^(n+k):=by
 rw[add_right_comm n k 1,pow_add,pow_add S n k,←mul_assoc]
 exact times h le_rfl
namespace Reduces
theorem refl(S:Submodule E Φ):Reduces S S:=
 ⟨le_rfl,0,by rw[pow_zero,pow_one,mul_one]⟩
theorem mul(h₁:Reduces S T)(h₂:Reduces U V):Reduces (S*U) (T*V):=by
 obtain⟨h₁,m,hm⟩:=h₁
 obtain⟨h₂,n,hn⟩:=h₂
 refine⟨times h₁ h₂,m+n,?_⟩
 have ht:=fixed_gap hn m
 rw[add_comm n m] at ht
 rw[mul_pow,mul_pow,mul_mul_mul_comm T]
 exact times (fixed_gap hm n) ht
theorem trans(h₁:Reduces S T)(h₂:Reduces T U):Reduces S U:=by
 obtain⟨h₁,m,hm⟩:=h₁
 obtain⟨h₂,n,hn⟩:=h₂
 refine⟨h₂.trans h₁,m+n,?_⟩
 rw[add_assoc]
 refine(fixed_power hm (n+1)).trans ((times hn (le_refl (S^m))).trans ?_)
 rw[mul_assoc,add_comm m n,pow_add]
 exact times le_rfl (times (times_pow h₁ n) le_rfl)
theorem pow(ha:Reduces S T)(n:ℕ):Reduces (S^n) (T^n):=by
 induction n with
 | zero=>simp only[pow_zero];exact refl _
 | succ n ih=>rw[pow_succ,pow_succ];exact ih.mul ha
theorem clear(ha:Reduces S T)(hx:x∈T)(hx':x≠0):
  ∃d:ℕ,x^d≠0∧ ∀n:ℕ,∀y∈S^n,x^d*y∈T^n*S^d:=by
 obtain⟨ht,d,h⟩:=ha
 refine⟨d,pow_ne_zero _ hx',fun n y hy=>fixed_power h n ?_⟩
 rw[pow_add]
 exact Submodule.mul_mem_mul (Submodule.pow_mem_pow S (ht hx) _) hy
end Reduces
end Aster71.Pool
end
end
/- AsterPoolCloud71 -/
section
/-! The subspace of coefficient products below a chosen total index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem Small.span{s:Set Φ}(hs:s.Finite)
  (h:∀x∈s,Small S T (Submodule.span E {x})):Small S T (Submodule.span E s):=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>
  rw[Submodule.span_empty]
  exact⟨bot_le,1,by rw[pow_one,Submodule.bot_mul];exact bot_le⟩
 | @insert x s hx hfin ih=>
  rw[Submodule.span_insert]
  exact(h x (Set.mem_insert ..)).sup (ih fun y hy=>h _ (Set.mem_insert_of_mem _ hy))
def cloud(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ):=
 Submodule.span E (Set.range f.coeff)
theorem cloud_coeff(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ)(i:ℕ):
  f.coeff i∈cloud E f:=Submodule.subset_span ⟨_,rfl⟩
theorem cloud_le:cloud E f≤S↔ ∀i,f.coeff i∈S:=by
 constructor
 · exact fun h i=>h (cloud_coeff E _ i)
 refine fun h=>Submodule.span_le.mpr ?_
 rintro _ ⟨i,rfl⟩
 exact h i
theorem cloud_mul(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  cloud E (f*g)≤cloud E f*cloud E g:=by
 apply cloud_le.mpr
 intro i
 rw[coeff_mul]
 exact Submodule.sum_mem _ fun _ _=>Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _)
instance cloud_finite:Module.Finite E (cloud E f):=
 Module.Finite.span_of_finite E f.finite_range_coeff
def prior(f g:Polynomial Φ)(n:ℕ):=
 {x | ∃i j:ℕ,i+j<n∧x=f.coeff i*g.coeff j}
theorem prior_finite(f g:Polynomial Φ)(n:ℕ):(prior f g n).Finite:=by
 refine(f.finite_range_coeff.mul g.finite_range_coeff).subset ?_
 rintro _ ⟨i,j,_,rfl⟩
 exact⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
theorem cross{i j a b:ℕ}(h:a+b=i+j)(he:(a,b)≠(i,j)):
  f.coeff a*g.coeff b*(f.coeff i*g.coeff j) ∈
   Submodule.span E (prior f g (i+j))*(cloud E f*cloud E g):=by
 rcases lt_or_ge a i with ha|ha
 · rw[show ∀x y z w:Φ,x*y*(z*w)=x*w*(z*y) by intros;ring]
   exact Submodule.mul_mem_mul (Submodule.subset_span ⟨a,j,by omega,rfl⟩)
    (Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _))
 have hb:b<j:=by
  by_contra! h'
  exact he (Prod.ext (by change a=i;omega) (by change b=j;omega))
 rw[mul_mul_mul_comm,show ∀x y z w:Φ,x*y*(z*w)=y*z*(x*w) by intros;ring]
 exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i,b,by omega,rfl⟩)
  (Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _))
end Aster71.Pool
end
end
/- AsterPoolStep71 -/
section
/-! Squaring any coefficient pair lowers one of the total indices modulo a product coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem diagonal{i j:ℕ}:
  Submodule.span E {f.coeff i*g.coeff j}^2 ≤
   (cloud E (f*g)⊔Submodule.span E (prior f g (i+j)))*(cloud E f*cloud E g):=by
 rw[sq,Submodule.span_mul_span,Set.singleton_mul_singleton,Submodule.span_singleton_le_iff_mem,
  Submodule.sup_mul]
 have h:=Submodule.mul_mem_mul (cloud_coeff E (f*g) (i+j))
  (Submodule.mul_mem_mul (cloud_coeff E f i) (cloud_coeff E g j))
 rw[coeff_mul,←sum_erase_add _ _ (show(i,j)∈antidiagonal (i+j) from mem_antidiagonal.mpr rfl),
  add_mul,sum_mul] at h
 suffices ∑p∈(antidiagonal (i+j)).erase (i,j),
   f.coeff p.1*g.coeff p.2*(f.coeff i*g.coeff j) ∈
   Submodule.span E (prior f g (i+j))*(cloud E f*cloud E g) by
  simpa only[add_sub_cancel_left] using sub_mem (Submodule.mem_sup_left h)
   (Submodule.mem_sup_right this)
 exact Submodule.sum_mem _ fun x hx=>
  cross (mem_antidiagonal.mp (mem_erase.mp hx).2) (mem_erase.mp hx).1
theorem pair(i j:ℕ):
  Small (cloud E f*cloud E g) (cloud E (f*g))
   (Submodule.span E {f.coeff i*g.coeff j}):=by
 generalize h:i+j=n
 induction n using Nat.strong_induction_on generalizing i j with
 | ind n ih=>
  refine Small.square (Submodule.span_singleton_le_iff_mem .. |>.mpr
   (Submodule.mul_mem_mul (cloud_coeff E _ _) (cloud_coeff E _ _)))
   ((Small.refl (cloud_mul E _ _)).sup (Small.span (prior_finite f g (i+j)) ?_)) diagonal
  rintro _ ⟨r,s,hs,rfl⟩
  exact ih (r+s) (by omega) r s rfl
theorem product(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  Reduces (cloud E f*cloud E g) (cloud E (f*g)):=by
 have hs:Small (cloud E f*cloud E g) (cloud E (f*g)) (cloud E f*cloud E g):=by
  conv=>arg 3;unfold cloud;rw[Submodule.span_mul_span]
  refine Small.span ((Finsupp.finite_range f.coeff).mul (Finsupp.finite_range g.coeff)) ?_
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact pair i j
 obtain⟨_,n,h⟩:=hs
 exact⟨cloud_mul E _ _,n,by rw[pow_succ];exact h⟩
end Aster71.Pool
end
end
/- AsterPoolParts71 -/
section
/-! Distinct monic factors and multiplicity budgets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
open UniqueFactorizationMonoid
def parts(h:Polynomial Φ):=(normalizedFactors h).toFinset
def copies(h f:Polynomial Φ):=(normalizedFactors h).count f
theorem good(hh:h≠0)(hf:f∈parts h):Irreducible f∧f.Monic∧f∣h:=
 (Polynomial.mem_normalizedFactors_iff hh).mp (Multiset.mem_toFinset.mp hf)
theorem size_pos(hh:h≠0)(hf:f∈parts h):0<f.natDegree:=
 Irreducible.natDegree_pos (good hh hf).1
theorem copies_pos(hf:f∈parts h):0<copies h f:=
 Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hf)
theorem rebuild(h:Polynomial Φ):
  C h.leadingCoeff*(∏f∈parts h,f^(copies h f))=h:=by
 have hx:=h.leadingCoeff_mul_prod_normalizedFactors
 rw[←(normalizedFactors h).map_id,Finset.prod_multiset_map_count] at hx
 exact hx
theorem budget(h:Polynomial Φ):
  (∑f∈parts h,copies h f*f.natDegree)=h.natDegree:=by
 have hx:=h.sum_natDegree_normalizedFactors
 rw[Finset.sum_multiset_map_count] at hx
 simpa only[smul_eq_mul,parts,copies] using hx
theorem size_le(hf:f∈parts h):copies h f*f.natDegree≤h.natDegree:=by
 conv=>rhs;rw[←budget]
 exact Finset.single_le_sum (f:=fun f=>copies h f*f.natDegree) (fun _ _=>Nat.zero_le _) hf
theorem copies_le(hh:h≠0)(hf:f∈parts h):copies h f≤h.natDegree:=
 (Nat.le_mul_of_pos_right _ (size_pos hh hf)).trans (size_le hf)
theorem distinct(hh:h≠0)(hf:f∈parts h)(hg:g∈parts h)(he:f≠g):IsCoprime f g:=by
 have h₁:=(good hh hf).1
 have h₂:=(good hh hg).1
 apply(h₁.coprime_iff_not_dvd).mpr
 intro hd
 exact he (eq_of_monic_of_associated (good hh hf).2.1 (good hh hg).2.1
  (h₁.associated_of_dvd h₂ hd))
end Aster71.Pool
end
end
/- AsterPoolSpread71 -/
section
/-! A single reduced subspace contains the simultaneous choices of factor coefficients. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{ι:Type}{I:Finset ι}
theorem product_mem{v:ι→Φ}{U:ι→ Submodule E Φ}(hv:∀i∈I,v i∈U i):
  ∏i∈I,v i∈ ∏i∈I,U i:=by
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty];exact Submodule.one_le.mp le_rfl
 | @insert i I hi ih=>
  rw[prod_insert hi,prod_insert hi]
  exact Submodule.mul_mem_mul (hv i (mem_insert_self ..))
   (ih (fun j hj=>hv _ (mem_insert_of_mem hj)))
theorem product_one{U:ι→ Submodule E Φ}(hv:∀i∈I,1∈U i):
  (1:Φ)∈ ∏i∈I,U i:=by
 simpa using product_mem (v:=fun _=>1) hv
theorem one_up(h:(1:Φ)∈S)(hm:m≤n):S^m≤S^n:=by
 obtain⟨n,rfl⟩:=Nat.exists_eq_add_of_le hm
 rw[pow_add]
 exact(mul_one (S^m)).symm.le.trans (times le_rfl (Submodule.one_le.mpr
  (by simpa using Submodule.pow_mem_pow S h n)))
theorem monic_cloud(E:Type)[Field E][Algebra E Φ](hf:Monic f):
  (1:Φ)∈cloud E f:=by rw[←show f.leadingCoeff=1 from hf];exact cloud_coeff E f f.natDegree
theorem cloud_constant(E:Type)[Field E][Algebra E Φ](x:Φ):
  cloud E (C x)=Submodule.span E {x}:=by
 apply le_antisymm
 · refine cloud_le.mpr fun i=> ?_
   rw[coeff_C]
   split
   · exact Submodule.mem_span_singleton_self _
   exact zero_mem _
 rw[Submodule.span_singleton_le_iff_mem]
 simpa using cloud_coeff E (C x) 0
theorem cloud_one(E:Type)[Field E][Algebra E Φ]:
  cloud E (1:Polynomial Φ)=1:=by
 rw[←map_one (C (R:=Φ)),cloud_constant,Submodule.one_eq_span]
theorem cloud_pow(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ)(n:ℕ):
  Reduces (cloud E f^n) (cloud E (f^n)):=by
 induction n with
 | zero=>rw[pow_zero,pow_zero,cloud_one];exact Reduces.refl _
 | succ n ih=>
  rw[pow_succ,pow_succ]
  exact(ih.mul (Reduces.refl _)).trans (product E _ _)
theorem cloud_prod(E:Type)[Field E][Algebra E Φ](I:Finset ι)
  (f:ι→ Polynomial Φ)(m:ι→ℕ):
  Reduces (∏i∈I,cloud E (f i)^m i) (cloud E (∏i∈I,f i^m i)):=by
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,cloud_one];exact Reduces.refl _
 | @insert i I hi ih=>
  rw[prod_insert hi,prod_insert hi]
  exact((cloud_pow E _ _).mul ih).trans (product E _ _)
def spread(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):=
 Submodule.span E {h.leadingCoeff} * ∏f∈parts h,cloud E f^copies h f
theorem tight(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):
  Reduces (spread E h) (cloud E h):=by
 unfold spread
 rw[←cloud_constant]
 have hu:=((Reduces.refl (cloud E (C h.leadingCoeff))).mul
  (cloud_prod E (parts h) id (copies h))).trans (product E _ _)
 simp only[id_eq,rebuild] at hu
 exact hu
end Aster71.Pool
end
end
/- AsterPoolDet71 -/
section
/-! The Sylvester determinant uses exactly the indicated numbers of columns from each space. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem product_fixed{v:Fin m→Φ}(hv:∀i,v i∈S):(∏i,v i)∈S^m:=by
 simpa using product_mem (I:=univ) (v:=v) (U:=fun _=>S) (fun i _=>hv i)
theorem resultant_mem(hf:cloud E f≤S)(hg:cloud E g≤T)(m n:ℕ):
  resultant f g m n∈S^n*T^m:=by
 rw[resultant,Matrix.det_apply,mul_comm (S^n)]
 apply Submodule.sum_mem
 intro σ _
 rw[Units.smul_def,Fin.prod_univ_add]
 rw[←Int.cast_smul_eq_zsmul E]
 apply Submodule.smul_mem
 apply Submodule.mul_mem_mul
 · refine product_fixed fun i=> ?_
   rw[sylvester,Matrix.of_apply,Fin.addCases_left]
   split
   · exact cloud_le.mp hg _
   exact zero_mem _
 refine product_fixed fun i=> ?_
 rw[sylvester,Matrix.of_apply,Fin.addCases_right]
 split
 · exact cloud_le.mp hf _
 exact zero_mem _
theorem derivative_cloud(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ):
  cloud E (derivative f)≤cloud E f:=by
 refine cloud_le.mpr fun i=> ?_
 rw[coeff_derivative,mul_comm,←Nat.cast_succ,←nsmul_eq_mul,←Nat.cast_smul_eq_nsmul E]
 exact Submodule.smul_mem _ _ (cloud_coeff E _ _)
theorem determinant(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  resultant f g∈cloud E f^g.natDegree*cloud E g^f.natDegree:=
 resultant_mem le_rfl le_rfl _ _
end Aster71.Pool
end
end
/- AsterPoolTranslate71 -/
section
/-! Translation of both label forms preserves the resultant, including redundant degrees on the right. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem resultant_shift_split(hf:f.Splits)(hg:g.natDegree≤n)(z:Φ):
  resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n:=by
 have hx:(taylor z f).roots.map (fun x=>x+z)=f.roots:=by
  simpa only[map_one,one_mul,taylor_apply] using
   f.map_roots_comp_C_mul_X_add_C 1 z isUnit_one
 have ht:=resultant_eq_prod_eval (taylor z f) (taylor z g) n (by simpa using hg)
  (hf.taylor z)
 rw[natDegree_taylor,leadingCoeff_taylor] at ht
 rw[ht,resultant_eq_prod_eval _ _ _ hg hf,←hx,Multiset.map_map]
 congr 2
 exact congrArg (fun w=>(taylor z f).roots.map w) (funext fun x=>taylor_eval z g x)
theorem resultant_shift(f:Polynomial Φ)(hg:g.natDegree≤n)(z:Φ):
  resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n:=by
 let ι:=algebraMap Φ (SplittingField f)
 apply ι.injective
 have ht:=resultant_shift_split (SplittingField.splits f)
  (show(g.map ι).natDegree≤n by simpa using hg) (ι z)
 rw[natDegree_map] at ht
 rw[←resultant_map_map,←resultant_map_map,map_taylor,map_taylor]
 exact ht
end Aster71.Pool
end
end
/- AsterPoolPulse71 -/
section
/-! A square array of pair resultants with padded derivative resultants on its diagonal. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem resultant_long(hf:f≠0)(hg:g.natDegree≤n)(hc:IsCoprime f g):
  resultant f g f.natDegree n≠0:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hg
 rw[resultant_add_right_deg _ _ _ _ _ le_rfl]
 exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) (resultant_ne_zero _ _ hc)
theorem derivative_regular[CharP Φ 2130706433](hf:Irreducible f)
  (h:f.natDegree<2130706433):IsCoprime f (derivative f):=by
 have hd:0<f.natDegree:=Irreducible.natDegree_pos hf
 have he:(f.natDegree:Φ)≠0:=
  (CharP.cast_eq_zero_iff Φ 2130706433 f.natDegree).not.mpr
   (Nat.not_dvd_of_pos_of_lt hd h)
 have hn:derivative f≠0:=by
  intro hz
  have hx:=coeff_derivative f (f.natDegree-1)
  rw[hz,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hd] at hx
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) he hx.symm
 refine hf.coprime_iff_not_dvd.mpr fun h'=> ?_
 have h₁:=natDegree_le_of_dvd h' hn
 have h₂:=natDegree_derivative_le f
 omega
def partner(f g:Polynomial Φ):=if f=g then derivative g else g
def pulse(f g:Polynomial Φ):=resultant f (partner f g) f.natDegree g.natDegree
theorem partner_degree(f g:Polynomial Φ):(partner f g).natDegree≤g.natDegree:=by
 unfold partner
 split
 · exact(natDegree_derivative_le _).trans (Nat.sub_le ..)
 exact le_rfl
theorem pulse_space(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  pulse f g∈cloud E f^g.natDegree*cloud E g^f.natDegree:=by
 apply resultant_mem le_rfl
 unfold partner
 split
 · exact derivative_cloud _ _
 exact le_rfl
theorem pulse_ne[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (hf:f∈parts h)(hg:g∈parts h):pulse f g≠0:=by
 apply resultant_long (good hh hf).1.ne_zero (partner_degree f g)
 unfold partner
 split
 next he=>
  subst g
  exact derivative_regular (good hh hf).1
   ((natDegree_le_of_dvd (good hh hf).2.2 hh).trans_lt hd)
 next he=>exact distinct hh hf hg he
def cluster(h:Polynomial Φ):=
 ∏f∈parts h,∏g∈parts h,pulse f g^(copies h f*copies h g)
def collision(h:Polynomial Φ)(l:ℕ):=h.leadingCoeff^(2*l)*cluster h
theorem collision_ne[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (l:ℕ):collision h l≠0:=
 mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hh))
  (prod_ne_zero_iff.mpr fun _ hf=>prod_ne_zero_iff.mpr fun _ hg=>
   pow_ne_zero _ (pulse_ne hh hd hf hg))
end Aster71.Pool
end
end
/- AsterPoolBundle71 -/
section
/-! Both copies of the coefficient degree budget suffice for every pair resultant. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem square_product{M ι:Type} [CommMonoid M](s:Finset ι)
  (v:ι→M)(p q:ι→ℕ):
  (∏i∈s, ∏j∈s,(v i^q j*v j^q i)^(p i*p j))=
   (∏i∈s,v i^p i)^(2*∑i∈s,p i*q i):=by
 have h:(∏i∈s,∏j∈s,(v i^p i)^(p j*q j))=
   (∏i∈s,v i^p i)^(∑j∈s,p j*q j):=by
  simp_rw [prod_pow_eq_pow_sum]
  rw[prod_pow]
 have h':(∏j∈s,∏i∈s,(v i^p i)^(p j*q j))=
   (∏i∈s,v i^p i)^(∑j∈s,p j*q j):=by rw[prod_comm,h]
 have h'' (i j:ι):(v i^q j*v j^q i)^(p i*p j)=
   (v i^p i)^(p j*q j)*(v j^p j)^(p i*q i):=by
  simp only[mul_pow,←pow_mul]
  congr 2<;>ring
 simp_rw [h'',prod_mul_distrib]
 rw[h,h',two_mul,pow_add]
def swarm(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):=
 ∏f∈parts h,cloud E f^copies h f
theorem cluster_space(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):
  cluster h∈swarm E h^(2*h.natDegree):=by
 unfold swarm cluster
 rw[←budget h,←square_product]
 exact product_mem fun f _=>product_mem fun g _=>
  Submodule.pow_mem_pow _ (pulse_space E f g) _
theorem swarm_one(E:Type)[Field E][Algebra E Φ](hh:h≠0):
  (1:Φ)∈swarm E h:=by
 refine product_one fun f hf=> ?_
 simpa using Submodule.pow_mem_pow _ (monic_cloud E (good hh hf).2.1) (copies h f)
theorem collision_space(E:Type)[Field E][Algebra E Φ](hh:h≠0)
  (hl:h.natDegree≤l):collision h l∈spread E h^(2*l):=by
 change h.leadingCoeff^(2*l)*cluster h∈(Submodule.span E {h.leadingCoeff}*swarm E h)^(2*l)
 rw[mul_pow]
 exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _)
  (one_up (swarm_one E hh) (Nat.mul_le_mul_left 2 hl) (cluster_space E _))
end Aster71.Pool
end
end
/- AsterPoolPeel71 -/
section
/-! Repeated differentiation detects exactly the multiplicity of a moving factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
def turn(δ:Derivation ℤ Φ Φ)(n:ℕ)(f:Polynomial Φ):=
 (coeffDer δ)^[n] f
theorem turn_coeff(δ:Derivation ℤ Φ Φ)(n:ℕ)(f:Polynomial Φ)(i:ℕ):
  (turn δ n f).coeff i=δ^[n] (f.coeff i):=by
 unfold turn
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw[Function.iterate_succ_apply',coeffDer_coeff,ih,Function.iterate_succ_apply']
theorem turn_degree(δ:Derivation ℤ Φ Φ)(n:ℕ)(f:Polynomial Φ):
  (turn δ n f).natDegree≤f.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[turn_coeff,coeff_eq_zero_of_natDegree_lt hi]
 exact Function.iterate_fixed (map_zero δ) _
theorem smaller(hm:Monic f)(hp:0<f.natDegree)(δ:Derivation ℤ Φ Φ):
  (coeffDer δ f).natDegree<f.natDegree:=by
 have h:(coeffDer δ f).natDegree≤f.natDegree:=turn_degree δ 1 f
 by_contra! h'
 have he:=le_antisymm h h'
 have hn:coeffDer δ f ≠0:=fun hz=>by rw[hz,natDegree_zero] at he;omega
 apply leadingCoeff_ne_zero.mpr hn
 rw[leadingCoeff,he,coeffDer_coeff,coeff_natDegree,hm.leadingCoeff]
 exact δ.map_one_eq_zero
theorem regular(hi:Irreducible f)(hm:Monic f)(ha:coeffDer δ f ≠0):
  IsCoprime f (coeffDer δ f):=by
 exact hi.coprime_iff_not_dvd.mpr fun hd=>
  (smaller hm (Irreducible.natDegree_pos hi) δ).not_ge (natDegree_le_of_dvd hd ha)
theorem peel(D:Derivation ℤ (Polynomial Φ) (Polynomial Φ))(f g:Polynomial Φ)(n:ℕ):
  ∃v,D^[n] (f^n*g)=(n.factorial:Polynomial Φ)*(D f)^n*g+f*v:=by
 induction n generalizing g with
 | zero=>exact⟨0,by simp⟩
 | succ n ih=>
  have he:D (f^(n+1)*g)=f^n*(f*D g+(n+1:Polynomial Φ)*D f*g):=by
   rw[D.leibniz,D.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
   ring
  rw[Function.iterate_succ_apply,he]
  obtain⟨v,hv⟩:=ih (f*D g+(n+1:Polynomial Φ)*D f*g)
  refine⟨v+(n.factorial:Polynomial Φ)*D f^n*D g,?_⟩
  rw[hv,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  ring
end Aster71.Pool
end
end
/- AsterPoolMoving71 -/
section
/-! Moving factors are coprime to the first derivative of the product that can detect them. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
def rest(h f:Polynomial Φ):=
 C h.leadingCoeff*∏g∈(parts h).erase f,g^copies h g
theorem join(hf:f∈parts h):f^copies h f*rest h f=h:=by
 rw[rest,mul_left_comm,Finset.mul_prod_erase _ (fun g=>g^copies h g) hf,rebuild]
theorem coprime_const(f:Polynomial Φ)(hx:x≠0):IsCoprime f (C x):=by
 refine⟨0,C x⁻¹,?_⟩
 rw[zero_mul,zero_add,←map_mul,inv_mul_cancel₀ hx,map_one]
theorem coprime_rest(hh:h≠0)(hf:f∈parts h):IsCoprime f (rest h f):=
 (coprime_const f (leadingCoeff_ne_zero.mpr hh)).mul_right
  (IsCoprime.prod_right fun _ hg=>(distinct hh hf (mem_erase.mp hg).2
   (Ne.symm (mem_erase.mp hg).1)).pow_right)
theorem factorial_good[CharP Φ 2130706433](hn:n<2130706433):
  (n.factorial:Φ)≠0:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.factorial_succ,Nat.cast_mul]
  exact mul_ne_zero ((CharP.cast_eq_zero_iff Φ 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn)) (ih (by omega))
def trial(δ:Derivation ℤ Φ Φ)(h f:Polynomial Φ)(l:ℕ):=
 resultant f (turn δ (copies h f) h) f.natDegree l
theorem first_turn(hf:f∈parts h)(δ:Derivation ℤ Φ Φ):
  ∃v,turn δ (copies h f) h=
   C ((copies h f).factorial:Φ)*(coeffDer δ f)^(copies h f)*rest h f+f*v:=by
 have he:=peel (coeffDer δ) f (rest h f) (copies h f)
 rw[join hf] at he
 simpa only[turn,map_natCast] using he
theorem trial_ne[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (hf:f∈parts h)(ha:coeffDer δ f≠0)(hl:h.natDegree≤l):trial δ h f l≠0:=by
 have h₀:=regular (good hh hf).1 (good hh hf).2.1 ha
 refine resultant_long (good hh hf).1.ne_zero ((turn_degree _ _ _).trans hl) ?_
 obtain⟨v,hv⟩:=first_turn hf δ
 rw[hv]
 exact(((coprime_const _ (factorial_good ((copies_le hh hf).trans_lt hd))).mul_right
  h₀.pow_right).mul_right (coprime_rest hh hf)).add_mul_left_right _
end Aster71.Pool
end
end
/- AsterPoolIdentity71 -/
section
/-! The derivative resultant decomposes into a power and a complementary resultant over the field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
variable{p₀ v:Polynomial Φ}
theorem split_mod(hs:f.Splits)(hf:f.Monic)
  (hg:g.natDegree≤m)(hh:h.natDegree≤n)(hp:p₀.natDegree≤l)
  (he:p₀=C x*g^k*h+f*v):
  resultant f p₀ f.natDegree l=
   x^f.natDegree*(resultant f g f.natDegree m)^k*resultant f h f.natDegree n:=by
 rw[resultant_eq_prod_eval _ _ _ hp hs,resultant_eq_prod_eval _ _ _ hg hs,
   resultant_eq_prod_eval _ _ _ hh hs,hf.leadingCoeff]
 have ht:f.roots.map p₀.eval=f.roots.map (fun z=>x*(g.eval z)^k*h.eval z):=by
  apply Multiset.map_congr rfl
  intro z hz
  have hx:f.eval z=0:=(mem_roots hf.ne_zero).mp hz
  rw[he,eval_add,eval_mul,eval_mul,eval_mul,eval_C,eval_pow,hx,zero_mul,add_zero]
 rw[ht,Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.prod_map_pow,
  Multiset.map_const',Multiset.prod_replicate,←hs.natDegree_eq_card_roots]
 simp
theorem resultant_mod(hf:f.Monic)
  (hg:g.natDegree≤m)(hh:h.natDegree≤n)(hp:p₀.natDegree≤l)
  (he:p₀=C x*g^k*h+f*v):
  resultant f p₀ f.natDegree l=
   x^f.natDegree*(resultant f g f.natDegree m)^k*resultant f h f.natDegree n:=by
 let ι:=algebraMap Φ (SplittingField f)
 have ht:=split_mod (SplittingField.splits f) (hf.map ι)
  (show(g.map ι).natDegree≤m by simpa using hg)
  (show(h.map ι).natDegree≤n by simpa using hh)
  (show(p₀.map ι).natDegree≤l by simpa using hp)
  (x:=ι x) (k:=k) (v:=v.map ι)
  (by rw[he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow])
 apply ι.injective
 simp only[map_mul,map_pow,←resultant_map_map]
 simp only[natDegree_map] at ht
 exact ht
theorem trial_identity(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (δ:Derivation ℤ Φ Φ):trial δ h f l =
  ((copies h f).factorial:Φ)^f.natDegree *
   (resultant f (coeffDer δ f) f.natDegree f.natDegree)^(copies h f) *
   resultant f (rest h f):=by
 obtain⟨v,hv⟩:=first_turn hf δ
 exact resultant_mod (good hh hf).2.1 (turn_degree δ 1 _) le_rfl
  ((turn_degree δ _ _).trans hl) hv
end Aster71.Pool
end
end
/- AsterPoolTrail71 -/
section
/-! One product of derivative resultants for all moving factors of large multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
def quota(δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(a:ℕ)(f:Polynomial Φ):=
 if coeffDer δ f≠0 then min a (copies h f) else 0
theorem quota_le(δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(a:ℕ)(f:Polynomial Φ):
  quota δ h a f≤copies h f∧quota δ h a f≤a:=by
 unfold quota
 split
 next h=>exact⟨min_le_right ..,min_le_left ..⟩
 exact⟨Nat.zero_le _,Nat.zero_le _⟩
def moving(δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(l a:ℕ):=
 h.leadingCoeff^l*∏f∈parts h,trial δ h f l^quota δ h a f
def trail(E:Type)[Field E][Algebra E Φ](δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(a:ℕ):=
 ∏f∈parts h,cloud E (turn δ (copies h f) h)^(f.natDegree*quota δ h a f)
theorem moving_ne[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (hl:h.natDegree≤l)(δ:Derivation ℤ Φ Φ)(a:ℕ):moving δ h l a≠0:=by
 refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hh))
  (prod_ne_zero_iff.mpr fun f hf=> ?_)
 unfold quota
 split
 next he=>exact pow_ne_zero _ (trial_ne hh hd hf he hl)
 rw[pow_zero]
 exact one_ne_zero
theorem moving_space(E:Type)[Field E][Algebra E Φ](hh:h≠0)
  (δ:Derivation ℤ Φ Φ)(l a:ℕ):
  moving δ h l a∈spread E h^l*trail E δ h a:=by
 unfold moving spread trail
 rw[mul_pow,mul_assoc,←prod_pow,←prod_mul_distrib]
 refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _)
  (product_mem fun f hf=> ?_)
 have he:trial δ h f l∈cloud E f^l*cloud E (turn δ (copies h f) h)^f.natDegree:=
  resultant_mem le_rfl le_rfl _ _
 have ht:=Submodule.pow_mem_pow _ he (quota δ h a f)
 rw[mul_pow,←pow_mul,←pow_mul] at ht
 rw[←pow_mul,mul_comm (copies h f)]
 exact times (one_up (monic_cloud E (good hh hf).2.1)
  (Nat.mul_le_mul_left _ (quota_le δ h a f).1)) le_rfl ht
end Aster71.Pool
end
end
/- AsterGaugeScale71 -/
section
/-! Discrete orders on rational sections. An inequality at zero is automatic. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
structure Scale(Φ:Type) [Field Φ] where
 val:Φ→ℚ
 integral:∀x,∃m:ℤ,val x=m
 times:∀x y,x≠0→y≠0→val (x*y)=val x+val y
 plus:∀x y,x≠0→y≠0→x+y≠0→min (val x) (val y)≤val (x+y)
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem Scale.one(v:Scale Φ):v.val 1=0:=by
 have h:=v.times _ _ one_ne_zero one_ne_zero
 rw[one_mul] at h
 linarith
theorem Scale.minus_one(v:Scale Φ):v.val (-1)=0:=by
 have h:=v.times _ _ (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
 rw[neg_mul_neg,one_mul,v.one] at h
 linarith
theorem Scale.neg(v:Scale Φ)(x:Φ):v.val (-x)=v.val x:=by
 by_cases hx:x=0
 · simp[hx]
 simpa only[neg_one_mul,v.minus_one,zero_add] using
  v.times _ _ (neg_ne_zero.mpr one_ne_zero) hx
theorem Scale.jump(hv:v.val x<v.val y):v.val x+1≤v.val y:=by
 obtain⟨a,ha⟩:=v.integral x
 obtain⟨b,hb⟩:=v.integral y
 rw[ha,hb] at hv ⊢
 exact_mod_cast Int.add_one_le_iff.mpr (show a<b by exact_mod_cast hv)
def Holds(v:Scale Φ)(x:Φ)(r:ℚ):=x≠0→ r≤v.val x
namespace Holds
theorem zero(v:Scale Φ)(q:ℚ):Holds v 0 q:=fun h=>(h rfl).elim
theorem one(v:Scale Φ):Holds v 1 0:=fun _=>v.one.ge
theorem self(v:Scale Φ)(x:Φ):Holds v x (v.val x):=fun _=>le_rfl
theorem mono(h:Holds v x α)(he:β≤α):Holds v x β:=fun hx=>he.trans (h hx)
theorem neg(h:Holds v x α):Holds v (-x) α:=by
 intro hx
 rw[v.neg]
 exact h (neg_ne_zero.mp hx)
theorem add(ha:Holds v x α)(hb:Holds v y α):Holds v (x+y) α:=by
 by_cases hx:x=0
 · simpa[hx] using hb
 by_cases hy:y=0
 · simpa[hy] using ha
 exact fun he=>(le_min (ha hx) (hb hy)).trans (v.plus x y hx hy he)
theorem sub(ha:Holds v x α)(hb:Holds v y α):Holds v (x-y) α:=by
 rw[sub_eq_add_neg]
 exact ha.add hb.neg
theorem mul(ha:Holds v x α)(hb:Holds v y β):Holds v (x*y) (α+β):=by
 intro he
 have hx:=left_ne_zero_of_mul he
 have hy:=right_ne_zero_of_mul he
 rw[v.times _ _ hx hy]
 exact add_le_add (ha hx) (hb hy)
theorem pow(ha:Holds v x α)(n:ℕ):Holds v (x^n) (n*α):=by
 induction n with
 | zero=>simpa using one v
 | succ n ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul ha
theorem nat(v:Scale Φ)(n:ℕ):Holds v (n:Φ) 0:=by
 induction n with
 | zero=>rw[Nat.cast_zero];exact zero _ _
 | succ n ih=>rw[Nat.cast_succ];exact ih.add (one _)
theorem int(v:Scale Φ)(n:ℤ):Holds v (n:Φ) 0:=by
 cases n with
 | ofNat i=>simpa using nat v i
 | negSucc i=>simpa using (nat v (i+1)).neg
end Holds
end Aster71.Gauge
end
end
/- AsterGaugeSum71 -/
section
/-! Finite sums and products for ordinary and strict valuation inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
variable{ι:Type}{I:Finset ι}{b₀:ι→Φ}{b₁:ι→ℚ}
theorem Holds.sum(hx:∀i∈I,Holds v (b₀ i) α):Holds v (∑i∈I,b₀ i) α:=by
 induction I using Finset.induction_on with
 | empty=>rw[sum_empty];exact zero _ _
 | @insert i I hi ih=>
  rw[sum_insert hi]
  exact(hx _ (mem_insert_self ..)).add (ih fun j hj=>hx j (mem_insert_of_mem hj))
theorem Holds.prod(hx:∀i∈I,Holds v (b₀ i) (b₁ i)):
  Holds v (∏i∈I,b₀ i) (∑i∈I,b₁ i):=by
 induction I using Finset.induction_on with
 | empty=>rw[sum_empty,prod_empty];exact one _
 | @insert i I hi ih=>
  rw[prod_insert hi,sum_insert hi]
  exact(hx _ (mem_insert_self ..)).mul (ih fun j hj=>hx j (mem_insert_of_mem hj))
def Above(v:Scale Φ)(x:Φ)(r:ℚ):=x≠0→ r<v.val x
theorem Above.add(ha:Above v x α)(hb:Above v y α):Above v (x+y) α:=by
 by_cases hx:x=0
 · simpa[hx] using hb
 by_cases hy:y=0
 · simpa[hy] using ha
 exact fun he=>(lt_min (ha hx) (hb hy)).trans_le (v.plus x y hx hy he)
theorem Above.sub(ha:Above v x α)(hb:Above v y α):Above v (x-y) α:=by
 rw[sub_eq_add_neg]
 exact ha.add (fun hn=>by rw[v.neg];exact hb (neg_ne_zero.mp hn))
theorem Above.sum(hx:∀i∈I,Above v (b₀ i) α):Above v (∑i∈I,b₀ i) α:=by
 induction I using Finset.induction_on with
 | empty=>rw[sum_empty];exact fun h=>(h rfl).elim
 | @insert i I hi ih=>
  rw[sum_insert hi]
  exact(hx _ (mem_insert_self ..)).add (ih fun j hj=>hx j (mem_insert_of_mem hj))
theorem Above.single{i:ι}(hi:i∈I)(hx:Above v (∑j∈I,b₀ j) α)
  (hy:∀j∈I,j≠i→ Above v (b₀ j) α):Above v (b₀ i) α:=by
 rw[←sum_erase_add _ _ hi] at hx
 have hh:=hx.sub (Above.sum (I:=I.erase i) (b₀:=b₀)
  (fun j hj=>hy _ (mem_erase.mp hj).2 (mem_erase.mp hj).1))
 rwa[add_sub_cancel_left] at hh
end Aster71.Gauge
end
end
/- AsterGaugeScore71 -/
section
/-! Weighted Gauss order and its first minimizing coefficient. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def cost(v:Scale Φ)(μ:ℚ)(f:Polynomial Φ)(i:ℕ):=v.val (f.coeff i)+μ*i
def score(v:Scale Φ)(μ:ℚ)(f:Polynomial Φ):=
 if h:f.support.Nonempty then f.support.inf' h (cost v μ f) else 0
theorem Scale.le_cost(v:Scale Φ)(μ:ℚ)(hi:f.coeff i≠0):
  score v μ f≤v.val (f.coeff i)+μ*i:=by
 have hm:=mem_support_iff.mpr hi
 rw[score,dite_eq_left (show f.support.Nonempty from ⟨_,hm⟩)]
 exact Finset.inf'_le _ hm
theorem Scale.coeff(v:Scale Φ)(μ:ℚ)(f:Polynomial Φ)(i:ℕ):
  Holds v (f.coeff i) (score v μ f-μ*i):=by
 exact fun hi=>sub_le_iff_le_add.mpr (v.le_cost μ hi)
theorem Scale.first(v:Scale Φ)(μ:ℚ)(hf:f≠0):
  ∃i,f.coeff i≠0∧v.val (f.coeff i)+μ*i=score v μ f ∧
   ∀j,f.coeff j≠0→v.val (f.coeff j)+μ*j=score v μ f→i≤j:=by
 have he:f.support.Nonempty:=support_nonempty.mpr hf
 obtain⟨i,hi,hi'⟩:=Finset.exists_mem_eq_inf' he (cost v μ f)
 let J:=f.support.filter fun j=>cost v μ f j=score v μ f
 have hj:J.Nonempty:=⟨i,mem_filter.mpr ⟨hi,by rw[score,dite_eq_left he,hi']⟩⟩
 obtain⟨hu,hv⟩:=mem_filter.mp (J.min'_mem hj)
 exact⟨_,mem_support_iff.mp hu,hv,fun j h h'=>
  Finset.min'_le J j (mem_filter.mpr ⟨mem_support_iff.mpr h,h'⟩)⟩
theorem le_score(hf:f≠0)(h:∀i,Holds v (f.coeff i) (α-μ*i)):α≤score v μ f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ hf
 rw[←he]
 exact sub_le_iff_le_add.mp (h i hi)
theorem Scale.plain(v:Scale Φ)(f:Polynomial Φ)(i:ℕ):
  Holds v (f.coeff i) (score v 0 f):=by simpa using v.coeff 0 f i
theorem Scale.low(v:Scale Φ)(hm:0≤μ)(hf:f≠0):score v 0 f≤score v μ f:=
 le_score hf fun i=>(v.plain _ _).mono (sub_le_self _ (by positivity))
theorem Scale.high(v:Scale Φ)(hm:0≤μ)(hf:f≠0):
  score v μ f≤score v 0 f+μ*f.natDegree:=by
 obtain⟨i,hi,he,_⟩:=v.first 0 hf
 simp only[zero_mul,add_zero] at he
 have h:=v.le_cost μ hi
 rw[he] at h
 exact h.trans (by gcongr;exact le_natDegree_of_ne_zero hi)
end Aster71.Gauge
end
end
/- AsterGaugeGauss71 -/
section
/-! Multiplicativity of the weighted Gauss order, breaking ties by the smallest label index. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem Scale.product(v:Scale Φ)(μ:ℚ)(hf:f≠0)(hg:g≠0):
  score v μ (f*g)=score v μ f+score v μ g:=by
 apply le_antisymm
 · by_contra! he
   obtain⟨i,hi,hi',hi₀⟩:=v.first μ hf
   obtain⟨j,hj,hj',hj₀⟩:=v.first μ hg
   have h:Above v ((f*g).coeff (i+j)) (score v μ f+score v μ g-μ*((i+j:ℕ):ℚ)):=
    fun ht=>(sub_lt_sub_right he _).trans_le (v.coeff _ _ _ ht)
   rw[coeff_mul] at h
   have hh:(i,j)∈antidiagonal (i+j):=mem_antidiagonal.mpr rfl
   suffices Above v (f.coeff i*g.coeff j) (score v μ f+score v μ g-μ*((i+j:ℕ):ℚ)) by
    have h₁:=this (mul_ne_zero hi hj)
    rw[v.times _ _ hi hj,Nat.cast_add] at h₁
    linarith
   refine Above.single (b₀:=fun p:ℕ×ℕ=>f.coeff p.1*g.coeff p.2) hh h ?_
   rintro ⟨r,s⟩ hrs hne hv
   have h₁:=left_ne_zero_of_mul hv
   have h₂:=right_ne_zero_of_mul hv
   have h₃:r+s=i+j:=mem_antidiagonal.mp hrs
   have h₄:=v.le_cost μ h₁
   have h₅:=v.le_cost μ h₂
   rw[v.times _ _ h₁ h₂,←h₃,Nat.cast_add]
   by_contra! h₆
   have h₇:=hi₀ r h₁ (by linarith)
   have h₈:=hj₀ s h₂ (by linarith)
   exact hne (Prod.ext (by change r=i;omega) (by change s=j;omega))
 refine le_score (mul_ne_zero hf hg) fun i=> ?_
 rw[coeff_mul]
 refine Holds.sum fun p hp=> ?_
 apply((v.coeff μ f p.1).mul (v.coeff μ g p.2)).mono
 rw[←mem_antidiagonal.mp hp,Nat.cast_add]
 linarith
end Aster71.Gauge
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterGaugeTranslate71 -/
section
/-! The gain over the coefficient minimum at a translated label lies in the degree interval. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem taylor_ne(z:Φ)(hf:f≠0):taylor z f ≠0:=by simpa using hf
theorem translate_plain(hz:Holds v z 0)(hf:f≠0):score v 0 f≤score v 0 (taylor z f):=by
 refine le_score (taylor_ne z hf) fun i=> ?_
 rw[zero_mul,sub_zero,taylor_coeff,eval_eq_sum_range]
 refine Holds.sum fun j _=> ?_
 rw[hasseDeriv_coeff]
 exact(((Holds.nat v _).mul (v.plain f _)).mul (hz.pow _)).mono (by simp)
theorem translated(hz:Holds v z 0)(hf:f≠0):score v 0 (taylor z f)=score v 0 f:=by
 apply le_antisymm _ (translate_plain hz hf)
 simpa only[taylor_taylor,neg_add_cancel,taylor_zero] using
  translate_plain hz.neg (taylor_ne z hf)
def gain(v:Scale Φ)(μ:ℚ)(z:Φ)(f:Polynomial Φ):=
 score v μ (taylor z f)-score v 0 f
theorem gain_nonneg(hz:Holds v z 0)(hm:0≤μ)(hf:f≠0):0≤gain v μ z f:=by
 rw[gain,sub_nonneg,←translated hz hf]
 exact v.low hm (taylor_ne z hf)
theorem gain_le(hz:Holds v z 0)(hm:0≤μ)(hf:f≠0):gain v μ z f≤μ*f.natDegree:=by
 have h:=v.high hm (taylor_ne z hf)
 rw[natDegree_taylor,translated hz hf] at h
 exact sub_le_iff_le_add'.mpr h
theorem gain_mul(v:Scale Φ)(μ:ℚ)(z:Φ)(hf:f≠0)(hg:g≠0):
  gain v μ z (f*g)=gain v μ z f+gain v μ z g:=by
 unfold gain
 rw[taylor_mul,v.product μ (taylor_ne z hf) (taylor_ne z hg),v.product 0 hf hg]
 ring
theorem score_const(v:Scale Φ)(μ:ℚ)(hx:x≠0):score v μ (C x)=v.val x:=by
 have hn:C x≠0:=C_ne_zero.mpr hx
 obtain⟨i,hi,he,_⟩:=v.first μ hn
 have hi₀:i=0:=Nat.eq_zero_of_le_zero ((le_natDegree_of_ne_zero hi).trans_eq (natDegree_C _))
 simpa[hi₀] using he.symm
theorem gain_const(v:Scale Φ)(μ:ℚ)(z:Φ)(hx:x≠0):gain v μ z (C x)=0:=by
 rw[gain,taylor_C,score_const v _ hx,score_const v _ hx,sub_self]
end Aster71.Gauge
end
end
/- AsterGaugeLog71 -/
section
/-! The ordinary and weighted Gauss orders decompose over the monic factors. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem log_sum(L:Polynomial Φ→ℚ)(hm:∀f g,f≠0→ g≠0→ L (f*g)=L f+L g)
  (hh:h≠0):
  L h=L (C h.leadingCoeff)+∑f∈parts h,(copies h f:ℚ)*L f:=by
 have hu:L 1=0:=by
  have he:=hm 1 1 one_ne_zero one_ne_zero
  rw[one_mul] at he
  linarith
 have hf (f) (h₁:f∈parts h):f≠0:=(good hh h₁).1.ne_zero
 have hp (f:Polynomial Φ) (hn:f≠0) (i:ℕ):L (f^i)=i*L f:=by
  induction i with
  | zero=>simp[hu]
  | succ i ih=>
   rw[pow_succ,hm _ _ (pow_ne_zero _ hn) hn,ih,Nat.cast_succ,add_mul,one_mul]
 have hm' (s:Finset (Polynomial Φ)) (hs:s⊆parts h):
   (∏f∈s,f^copies h f)≠0:=prod_ne_zero_iff.mpr fun f h₁=>pow_ne_zero _ (hf _ (hs h₁))
 have ha (s:Finset (Polynomial Φ)) (hs:s⊆parts h):
   L (∏f∈s,f^copies h f)=∑f∈s,(copies h f:ℚ)*L f:=by
  induction s using Finset.induction_on with
  | empty=>simp[hu]
  | @insert f I hi ih=>
   have hn:=hf f (hs (mem_insert_self ..))
   have hs':=(insert_subset_iff.mp hs).2
   rw[prod_insert hi,sum_insert hi,hm _ _ (pow_ne_zero _ hn) (hm' I hs'),ih hs',hp f hn]
 conv=>lhs;rw[←rebuild h]
 rw[hm _ _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh)) (hm' _ le_rfl),ha _ le_rfl]
theorem score_sum(v:Scale Φ)(hh:h≠0):
  score v 0 h=v.val h.leadingCoeff+∑f∈parts h,(copies h f:ℚ)*score v 0 f:=by
 rw[log_sum (score v 0) (fun _ _=>v.product 0) hh,
  score_const v _ (leadingCoeff_ne_zero.mpr hh)]
theorem gain_sum(v:Scale Φ)(μ:ℚ)(z:Φ)(hh:h≠0):
  gain v μ z h=∑f∈parts h,(copies h f:ℚ)*gain v μ z f:=by
 rw[log_sum (gain v μ z) (fun _ _=>gain_mul v μ z) hh,
  gain_const v _ _ (leadingCoeff_ne_zero.mpr hh),zero_add]
theorem monic_nonpos(v:Scale Φ)(hm:Monic f):score v 0 f≤0:=by
 have hh:=v.plain f f.natDegree
 rw[coeff_natDegree,hm.leadingCoeff] at hh
 exact(hh one_ne_zero).trans_eq v.one
end Aster71.Gauge
end
end
/- AsterGaugeRamp71 -/
section
/-! The discrete clipped ramp after a fractional displacement dominates its telescoping interpolation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def ramp(β:ℚ)(i:ℕ):=max 0 (β-i)
def stairs(β:ℚ)(n:ℕ):= ∑i∈range n,ramp β i
theorem ramp_ge(β:ℚ)(i:ℕ):0≤ramp β i:=le_max_left _ _
theorem ramp_ge'(β:ℚ)(i:ℕ):β-i≤ramp β i:=le_max_right _ _
theorem ramp_zero(h:β≤n):ramp β n=0:=
 max_eq_left (sub_nonpos.mpr h)
theorem ramp_start(h:0≤β):ramp β 0=β:=by simp[ramp,h]
theorem ramp_step(ha:0≤α)(ha':α≤1)(β:ℚ)(i:ℕ):
  α*(ramp β i-ramp β (i+1))≤ramp β i-ramp (β-α) i:=by
 have h₁:=mul_le_mul_of_nonneg_left (ramp_ge' β i) (sub_nonneg.mpr ha')
 have h₂:=mul_le_mul_of_nonneg_left (ramp_ge' β (i+1)) ha
 rw[Nat.cast_add,Nat.cast_one] at h₂
 have h₃:ramp (β-α) i≤(1-α)*ramp β i+α*ramp β (i+1):=
  max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') (ramp_ge _ _))
   (mul_nonneg ha (ramp_ge _ _))) (by linarith only[h₁,h₂])
 linarith only[h₃]
theorem drop_stairs(ha:0≤α)(ha':α≤1)(hb:0≤β)(hb':β≤n):
  α*β≤stairs β n-stairs (β-α) n:=by
 have hx:=sum_le_sum (s:=range n) (fun i _=>ramp_step ha ha' β i)
 rw[←mul_sum,sum_range_sub',ramp_start hb,ramp_zero hb',sub_zero,sum_sub_distrib] at hx
 exact hx
theorem stairs_mono(β:ℚ)(h:m≤n):stairs β m≤stairs β n:=
 sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _=>ramp_ge _ _)
theorem stairs_end(h:m≤n):stairs m m=stairs m n:=by
 apply sum_subset (range_mono h)
 intro i _ hi
 exact ramp_zero (by exact_mod_cast (not_lt.mp (mt mem_range.mpr hi)))
theorem stairs_split(hb:0≤β)(m n:ℕ):
  stairs (m+β) (m+n)=stairs m m+m*β+stairs β n:=by
 have he (i:ℕ) (hi:i∈range m):ramp (m+β) i=ramp m i+β:=by
  have h:(i:ℚ)≤m:=by exact_mod_cast (mem_range.mp hi).le
  rw[ramp,ramp,max_eq_right (by linarith),max_eq_right (by linarith)]
  ring
 have hh (i:ℕ):ramp (m+β) (m+i)=ramp β i:=by
  rw[ramp,ramp,Nat.cast_add,add_sub_add_left_eq_sub]
 rw[stairs,sum_range_add,sum_congr rfl he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
 simp_rw [hh]
 rfl
end Aster71.Gauge
end
end
/- AsterGaugeRows71 -/
section
/-! Fractional ramp inequality and a valuation bound using a row and column potential. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem ramp_add(h:i≤j)(α β:ℚ):
  ramp (α+β) j≤ramp α (j-i)+ramp β i:=by
 refine max_le (add_nonneg (ramp_ge _ _) (ramp_ge _ _)) ?_
 have h₁:=ramp_ge' α (j-i)
 rw[Nat.cast_sub h] at h₁
 linarith only[h₁,ramp_ge' β i]
theorem stairs_gap(ha:0≤α)(ha':α≤m)(hb:0≤β)(hb':β≤n):
  ∃c:ℕ,c≤m∧α*β≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n:=by
 let c:= ⌊α⌋₊
 have hc:(c:ℚ)≤α:=Nat.floor_le ha
 have hcm:c≤m:=by exact_mod_cast hc.trans ha'
 have h₁:=drop_stairs (sub_nonneg.mpr hc) (show α-c≤1 by
  have h:α<(c:ℚ)+1:=Nat.lt_floor_add_one α
  linarith) hb hb'
 have h₂:=stairs_mono (c+β) (Nat.add_le_add_right hcm n)
 rw[stairs_split hb] at h₂
 refine⟨c,hcm,?_⟩
 rw[←stairs_end hcm]
 linarith only[h₁,h₂]
theorem det_rows(M:Matrix (Fin m) (Fin m) Φ)(r c:Fin m→ℚ)
  (h:∀i j,Holds v (M i j) (r i+c j)):
  Holds v M.det ((∑i,r i)+∑i,c i):=by
 rw[Matrix.det_apply']
 apply Holds.sum
 intro σ _
 have hp:=Holds.prod (I:=univ) (b₀:=fun i=>M (σ i) i) (b₁:=fun i=>r (σ i)+c i)
  (fun i _=>h (σ i) i)
 rw[sum_add_distrib,Equiv.sum_comp σ r] at hp
 exact((Holds.int v _).mul hp).mono (by simp)
theorem row_total(α μ:ℚ)(m:ℕ):
  (∑i:Fin m,μ*ramp α i)=μ*stairs α m:=by
 rw[←mul_sum,stairs,←Fin.sum_univ_eq_sum_range]
theorem col_total(α μ γ:ℚ)(m:ℕ):
  (∑i:Fin m,(γ-μ*ramp α i))=m*γ-μ*stairs α m:=by
 rw[sum_sub_distrib,row_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
end Aster71.Gauge
end
end
/- AsterGaugeSylvester71 -/
section
/-! Weighted resultant estimates follow directly from shifted columns for fractional label costs. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
structure Prices(v:Scale Φ) (μ:ℚ) (f:Polynomial Φ) (m:ℕ) (q₀ α:ℚ):Prop where
 low:0≤α
 high:α≤m
 plain:∀i,Holds v (f.coeff i) q₀
 tilt:∀i,Holds v (f.coeff i) (q₀+μ*α-μ*i)
theorem Prices.column(hf:Prices v μ f m q₀ α)(hμ:0≤μ)(β:ℚ)(h:i≤j):
  Holds v (f.coeff (j-i)) (μ*ramp (α+β) j+(q₀-μ*ramp β i)):=by
 have he:=mul_le_mul_of_nonneg_left (ramp_add h α β) hμ
 rw[mul_add] at he
 by_cases hi:α≤((j-i:ℕ):ℚ)
 · rw[ramp_zero hi] at he
   exact(hf.plain _).mono (by linarith)
 rw[show ramp α (j-i)=α-((j-i:ℕ):ℚ) from max_eq_right (sub_nonneg.mpr (le_of_not_ge hi))] at he
 exact(hf.tilt _).mono (by linarith)
theorem resultant_price (hf : Prices v μ f m q₀ α) (hg : Prices v μ g n q₁ β)
    (hμ : 0≤μ) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*(α*β)) := by
  obtain ⟨c,_,hc⟩ := stairs_gap hf.low hf.high hg.low hg.high
  let R := fun i:Fin (m+n) => μ*ramp (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*ramp c u) (fun u:Fin n => q₀-μ*ramp (β-(α-c)) u)
  have h (i j : Fin (m+n)) : Holds v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (det_rows _ R D h).mono ?_
  unfold R D
  rw [row_total,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,col_total]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]
end Aster71.Gauge
end
end
/- AsterGaugePrices71 -/
section
/-! Prices after translation and after the derivative in the label variable. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def lift(v:Scale Φ)(μ:ℚ)(z:Φ)(f:Polynomial Φ):=
 gain v μ z f/μ
theorem gain_eq(hμ:0<μ)(v:Scale Φ)(z:Φ)(f:Polynomial Φ):
  μ*lift v μ z f=gain v μ z f:=mul_div_cancel₀ _ hμ.ne'
theorem Prices.base(h:∀i,Holds v (f.coeff i) q₀)(hμ:0≤μ)(m:ℕ):
  Prices v μ f m q₀ 0:=by
 refine⟨le_rfl,Nat.cast_nonneg _,h,fun i=>(h i).mono ?_⟩
 rw[mul_zero,add_zero]
 exact sub_le_self _ (by positivity)
theorem price_shift(hz:Holds v z 0)(hμ:0<μ)(hf:f≠0):
  Prices v μ (taylor z f) f.natDegree (score v 0 f) (lift v μ z f):=by
 refine⟨div_nonneg (gain_nonneg hz hμ.le hf) hμ.le,?_,?_,?_⟩
 · rw[lift,div_le_iff₀' hμ]
   exact gain_le hz hμ.le hf
 · intro i
   rw[←translated hz hf]
   exact v.plain _ _
 intro i
 rw[gain_eq hμ,gain,add_sub_cancel]
 exact v.coeff _ _ _
theorem Prices.derivative_form(hf:Prices v μ f m q₀ α)(hμ:0<μ):
  Prices v μ (derivative f) m q₀ (max 0 (α-1)):=by
 have hh (i:ℕ) {γ:ℚ} (hi:Holds v (f.coeff (i+1)) γ):
   Holds v ((derivative f).coeff i) γ:=by
  rw[coeff_derivative,←Nat.cast_succ]
  exact(hi.mul (Holds.nat _ _)).mono (by simp)
 refine⟨le_max_left _ _,max_le (Nat.cast_nonneg _) (by linarith only[hf.high]),
  fun i=>hh _ (hf.plain _),fun i=> ?_⟩
 rcases le_total 0 (α-1) with he|he
 · rw[max_eq_right he]
   apply(hh i (hf.tilt _)).mono
   push_cast
   linarith
 rw[max_eq_left he,mul_zero,add_zero]
 exact(hh i (hf.plain _)).mono (sub_le_self _ (by positivity))
end Aster71.Gauge
end
end
/- AsterGaugePulse71 -/
section
/-! Gain on the pair and derivative resultants after translating the label. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem lift_nonneg(hz:Holds v z 0)(hμ:0<μ)(hf:f≠0):0≤lift v μ z f:=
 (price_shift hz hμ hf).low
theorem lift_sum(v:Scale Φ)(μ:ℚ)(z:Φ)(hh:h≠0):
  lift v μ z h=∑f∈parts h,(copies h f:ℚ)*lift v μ z f:=by
 unfold lift
 rw[gain_sum v μ z hh,sum_div]
 exact sum_congr rfl fun f _=>by rw[mul_div_assoc]
def price(v:Scale Φ)(μ:ℚ)(z:Φ)(f g:Polynomial Φ):=
 g.natDegree*score v 0 f+f.natDegree*score v 0 g+
  μ*(lift v μ z f*lift v μ z g-(if g=f then lift v μ z f else 0))
theorem pulse_price(hz:Holds v z 0)(hμ:0<μ)(hf:f≠0)(hg:g≠0):
  Holds v (pulse f g) (price v μ z f g):=by
 have h₁:=price_shift hz hμ hf
 have h₂:=price_shift hz hμ hg
 rw[pulse,←resultant_shift f (partner_degree f g) z,price,partner]
 by_cases he:f=g
 · subst g
   rw[ite_eq_left rfl,ite_eq_left rfl,taylor_derivative]
   refine(resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
   apply add_le_add_right
   rw[←mul_sub_one]
   exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁.low) hμ.le
 rw[ite_eq_right he,ite_eq_right (Ne.symm he),sub_zero]
 exact resultant_price h₁ h₂ hμ.le
theorem simple_price(v:Scale Φ)(f g:Polynomial Φ):
  Holds v (resultant f g) (g.natDegree*score v 0 f+f.natDegree*score v 0 g):=by
 simpa using resultant_price (Prices.base (v.plain f) (le_refl 0) f.natDegree)
  (Prices.base (v.plain g) (le_refl 0) g.natDegree) le_rfl
end Aster71.Gauge
end
end
/- AsterGaugePairSum71 -/
section
/-! The double sum is a square with just one diagonal correction at each factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
variable{ι:Type}{I:Finset ι}{b₀:ι→Φ}{b₁:ι→ℚ}
theorem rectangle(I:Finset ι)(a b:ι→ℚ):
  (∑i∈I, ∑j∈I,a i*b j)=(∑i∈I,a i)*(∑j∈I,b j):=by
 simp_rw [←mul_sum]
 rw[sum_mul]
variable[DecidableEq ι]
theorem diagonal_tax(I:Finset ι)(a b:ι→ℚ):
  (∑i∈I, ∑j∈I,(if j=i then a i*(a i*b i) else 0)) =
   ∑i∈I,a i*(a i*b i):=by
 exact sum_congr rfl fun i hi=>by rw[sum_ite_eq',ite_eq_left hi]
theorem pair_charge(I:Finset ι)(a b c d:ι→ℚ)(μ:ℚ):
  (∑i∈I,∑j∈I,a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0)))) =
   2*(∑i∈I,a i*d i)*(∑i∈I,a i*c i) +
    μ*((∑i∈I,a i*b i)^2-∑i∈I,a i*(a i*b i)):=by
 have he (i j:ι):
   a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0))) =
   (a i*c i)*(a j*d j)+(a i*d i)*(a j*c j)+
    μ*((a i*b i)*(a j*b j)-(if j=i then a i*(a i*b i) else 0)):=by
  by_cases hx:j=i
  · subst j
    rw[ite_eq_left rfl,ite_eq_left rfl]
    ring
  rw[ite_eq_right hx,ite_eq_right hx]
  ring
 simp_rw [he,sum_add_distrib,←mul_sum,sum_sub_distrib]
 rw[←sum_mul,←sum_mul,
  rectangle I (fun i=>a i*b i) (fun j=>a j*b j),diagonal_tax]
 ring
theorem units(h:Polynomial Φ):
  (∑f∈parts h,(copies h f:ℚ)*f.natDegree)=h.natDegree:=by
 exact_mod_cast budget h
theorem total_price(v:Scale Φ)(μ:ℚ)(z:Φ)(hh:h≠0):
  (∑f∈parts h,∑g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g) =
   2*h.natDegree*(score v 0 h-v.val h.leadingCoeff)+
    μ*((lift v μ z h)^2-∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)):=by
 simp only[Nat.cast_mul,price]
 rw[pair_charge (parts h) (fun f=>(copies h f:ℚ)) (lift v μ z) (score v 0)
  (fun f=>(f.natDegree:ℚ)) μ,units,←lift_sum _ _ _ hh,score_sum _ hh,add_sub_cancel_left]
end Aster71.Gauge
end
end
/- AsterGaugeRetain71 -/
section
/-! At a point free of high multiplicities the aggregate collision has the full target order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem total_nonpos(v:Scale Φ)(hh:h≠0):score v 0 h-v.val h.leadingCoeff≤0:=by
 rw[score_sum v hh,add_sub_cancel_left]
 exact sum_nonpos fun _ hf=>
  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (monic_nonpos v (good hh hf).2.1)
def free(v:Scale Φ)(μ:ℚ)(z:Φ)(h:Polynomial Φ)(a:ℕ):=
 ∀f∈parts h,0<lift v μ z f→copies h f≤a
theorem free.tax(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)(hh:h≠0):
  (∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f))≤a*lift v μ z h:=by
 rw[lift_sum _ _ _ hh,mul_sum]
 apply sum_le_sum
 intro f hf
 rw[mul_left_comm (a:ℚ)]
 have hv:=lift_nonneg hz hμ (good hh hf).1.ne_zero
 rcases hv.eq_or_lt with he|he
 · simp[←he]
 have h₁:=ht f hf he
 gcongr
theorem baseline(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)(hh:h≠0)
  (hl:h.natDegree≤l):
  Holds v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-a*lift v μ z h)):=by
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  exact(pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
 rw[total_price _ _ _ hh] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have h₁:=mul_le_mul_of_nonneg_left (ht.tax hz hμ hh) hμ.le
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 push_cast
 linarith only[h₁,h₂]
theorem supporting(hu:0≤ω)(hμ:0≤μ)(ha:0≤α)(hτ:α≤τ)(hl:τ≤γ)
  (hs:μ*τ≤ω+μ*β):
  μ*τ*(τ-α)≤2*γ*ω+μ*(β^2-α*β):=by
 have h₁:=mul_le_mul_of_nonneg_left hs (show 0≤2*τ-α by linarith)
 have h₂:=mul_le_mul_of_nonneg_right (show 2*τ-α≤2*γ by linarith) hu
 have h₃:=mul_nonneg hμ (sq_nonneg (τ-β))
 linarith only[h₁,h₂,h₃]
theorem retained(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)(hh:h≠0)
  (hl:h.natDegree≤l)(hu:0≤score v 0 h)(ha:(a:ℚ)≤τ)(hl':τ≤l)
  (hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*τ*(τ-a)):=by
 refine(baseline ht hz hμ hh hl).mono (supporting hu hμ.le (Nat.cast_nonneg _) ha hl' ?_)
 rw[gain_eq hμ,gain,add_sub_cancel]
 exact hs
end Aster71.Gauge
end
end
/- AsterGaugeSteady71 -/
section
/-! A derivation preserving the point and its order detects every positive label gain. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def Steady(v:Scale Φ)(δ:Derivation ℤ Φ Φ):=
 ∀x q,Holds v x q→Holds v (δ x) q
theorem shift_fixed(hz:δ z=0)(f:Polynomial Φ):
  taylor z (coeffDer δ f)=coeffDer δ (taylor z f):=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  induction n with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,coeffDer_C,taylor_C,taylor_C,coeffDer_C]
  | succ n ih=>
   have hX:coeffDer δ Polynomial.X=0:=by ext i;rw[coeffDer_coeff,coeff_X];split<;>simp
   rw[mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hX,mul_zero,zero_add,taylor_mul,ih,
    taylor_X,map_add _ Polynomial.X,hX,coeffDer_C,hz,map_zero,add_zero,mul_zero,zero_add]
theorem Prices.steady(hv:Steady v δ)(hf:Prices v μ f m q₀ α):
  Prices v μ (coeffDer δ f) m q₀ α:=
 ⟨hf.low,hf.high,fun i=>hv _ _ (hf.plain i),fun i=>hv _ _ (hf.tilt i)⟩
theorem first_positive(hz:Holds v z 0)(hμ:0<μ)(hf:f≠0)(hp:0<f.natDegree)
  (ha:0<lift v μ z f):
  Prices v 1 (taylor z f) f.natDegree (score v 0 f) 1:=by
 have hh:=price_shift hz hμ hf
 refine⟨zero_le_one,by exact_mod_cast hp,hh.plain,fun i=> ?_⟩
 rcases Nat.eq_zero_or_pos i with rfl|hi
 · intro hv
   have h₁:=hh.tilt 0 hv
   rw[Nat.cast_zero,mul_zero,sub_zero] at h₁ ⊢
   obtain⟨j,hj,he,_⟩:=v.first 0 hf
   simp only[zero_mul,add_zero] at he
   rw[←he] at h₁ ⊢
   rw[one_mul]
   exact Scale.jump ((lt_add_of_pos_right _ (mul_pos hμ ha)).trans_le h₁)
 refine(hh.plain i).mono ?_
 have h₁:(1:ℚ)≤ i:=by exact_mod_cast hi
 linarith
theorem paired(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hf:f≠0)(hp:0<f.natDegree)(ha:0<lift v μ z f):
  Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
   (2*f.natDegree*score v 0 f+1):=by
 have h₁:=first_positive hz hμ hf hp ha
 rw[←resultant_shift f (show(coeffDer δ f).natDegree≤f.natDegree from turn_degree δ 1 _) z,
  shift_fixed hc]
 exact(resultant_price h₁ (h₁.steady hv) zero_le_one).mono (by linarith)
end Aster71.Gauge
end
end
/- AsterGaugeTrial71 -/
section
/-! A positive moving occurrence gains at least its multiplicity beyond the baseline resultant order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem Steady.turns(hv:Steady v δ)(hx:Holds v x α)(n:ℕ):
  Holds v (δ^[n] x) α:=by
 induction n with
 | zero=>exact hx
 | succ n ih=>rw[Function.iterate_succ_apply'];exact hv _ _ ih
theorem basic_trial(hv:Steady v δ)(hu:0≤score v 0 h)(f:Polynomial Φ)(l:ℕ):
  Holds v (trial δ h f l) (l*score v 0 f):=by
 have hg (i:ℕ):Holds v ((turn δ (copies h f) h).coeff i) 0:=by
  rw[turn_coeff]
  exact hv.turns ((v.plain h _).mono hu) _
 simpa[trial] using resultant_price (Prices.base (v.plain f) (le_refl 0) f.natDegree)
  (Prices.base hg (le_refl 0) l) le_rfl
theorem Scale.power(v:Scale Φ)(μ:ℚ)(hf:f≠0)(n:ℕ):
  score v μ (f^n)=n*score v μ f:=by
 induction n with
 | zero=>
  rw[pow_zero,←map_one (C (R:=Φ)),score_const _ _ one_ne_zero,v.one,Nat.cast_zero,zero_mul]
 | succ n ih=>
  rw[pow_succ,v.product _ (pow_ne_zero _ hf) hf,ih,Nat.cast_succ,add_mul,one_mul]
theorem rest_formula(v:Scale Φ)(hh:h≠0)(hf:f∈parts h):
  ((rest h f).natDegree:ℚ)=h.natDegree-(copies h f:ℚ)*f.natDegree ∧
  score v 0 (rest h f)=score v 0 h-copies h f*score v 0 f:=by
 have hf₀:=(good hh hf).1.ne_zero
 have hr:=right_ne_zero_of_mul (show f^copies h f*rest h f≠0 by rw[Pool.join hf];exact hh)
 have hd:=natDegree_mul (pow_ne_zero (copies h f) hf₀) hr
 have hs:=v.product 0 (pow_ne_zero (copies h f) hf₀) hr
 rw[Pool.join hf,natDegree_pow] at hd
 rw[Pool.join hf,v.power _ hf₀] at hs
 exact⟨eq_sub_of_add_eq' (by exact_mod_cast hd.symm),eq_sub_of_add_eq' hs.symm⟩
theorem strong_trial(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (ha:0<lift v μ z f):
  Holds v (trial δ h f l) (l*score v 0 f+copies h f):=by
 have h₁:=paired hv hz hc hμ (good hh hf).1.ne_zero (size_pos hh hf) ha
 rw[trial_identity hh hf hl]
 refine((((Holds.nat v _).pow _).mul (h₁.pow _)).mul (simple_price _ _ _)).mono ?_
 obtain⟨hd,hs⟩:=rest_formula v hh hf
 rw[hd,hs]
 have h₂:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
 have h₃:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (monic_nonpos v (good hh hf).2.1)
 linarith only[h₂,h₃]
end Aster71.Gauge
end
end
/- AsterGaugeMoving71 -/
section
/-! A large moving factor contributes the square of the multiplicity threshold. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem moving_gain(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (ha:0<lift v μ z f)(hb:a≤copies h f)(he:coeffDer δ f≠0):
  Holds v (moving δ h l a) (a^2:ℚ):=by
 have step (g) (hg:g∈parts h):
   Holds v (trial δ h g l^quota δ h a g)
    (l*(copies h g*score v 0 g)+(if g=f then (a^2:ℚ) else 0)):=by
  by_cases hgf:g=f
  · subst g
    rw[quota,ite_eq_left he,min_eq_left hb,ite_eq_left rfl]
    refine((strong_trial hv hz hc hμ hu hh hf hl ha).pow a).mono ?_
    have h₁:(a:ℚ)≤copies h f:=by exact_mod_cast hb
    have h₂:=mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a)
    have h₃:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
     (monic_nonpos v (good hh hf).2.1)
    have h₄:=mul_le_mul_of_nonpos_right h₁ h₃
    linarith only[h₂,h₄]
  rw[ite_eq_right hgf,add_zero]
  refine((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
  have h₁:(quota δ h a g:ℚ)≤copies h g:=by exact_mod_cast (quota_le δ h a g).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (monic_nonpos v (good hh hg).2.1)
  rw[mul_left_comm (l:ℚ)]
  exact mul_le_mul_of_nonpos_right h₁ h₂
 have hs:=Holds.prod step
 rw[sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
 refine(((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[score_sum _ hh] at h₁
 linarith only[h₁]
end Aster71.Gauge
end
end
/- AsterGaugeDepth71 -/
section
/-! The least degree of a normal representative computes the intrinsic point order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def Depth(φ:MvPolynomial Coord E →+* Φ)(u:Coord→E)(x:Φ)(n:ℕ):=
 ∃P a,φ P=x∧Leaf (RingHom.ker φ) u (Ideal.Quotient.mk _ P) a∧a.degree=n
namespace Depth
theorem exists_at(hm:Marked (RingHom.ker φ) u)(hp:φ P≠0):∃n,Depth φ u (φ P) n:=by
 have h:Ideal.Quotient.mk (RingHom.ker φ) P≠0:=
  mt Ideal.Quotient.eq_zero_iff_mem.mp hp
 obtain⟨a,ha⟩:=hm.leaf h
 exact⟨_,P,a,rfl,ha,rfl⟩
theorem one(φ:MvPolynomial Coord E →+* Φ)(u:Coord→E):Depth φ u 1 0:=by
 refine⟨1,0,map_one _,?_,map_zero _⟩
 rw[map_one]
 exact Leaf.one u
theorem mul(hx:Depth φ u x m)(hy:Depth φ u y n):Depth φ u (x*y) (m+n):=by
 obtain⟨A,a,rfl,h₁,rfl⟩:=hx
 obtain⟨B,b,rfl,h₂,rfl⟩:=hy
 exact⟨A*B,a+b,map_mul ..,by rw[map_mul];exact h₁.mul h₂,map_add ..⟩
theorem ne(hx:Depth φ u x m)(hm:Marked (RingHom.ker φ) u):x≠0:=by
 obtain⟨A,a,rfl,h₁,_⟩:=hx
 exact fun h=>h₁.ne hm (Ideal.Quotient.eq_zero_iff_mem.mpr h)
theorem same(hx:Depth φ u x m)(hy:Depth φ u x n)
  (hm:Marked (RingHom.ker φ) u):m=n:=by
 obtain⟨A,a,rfl,h₁,rfl⟩:=hx
 obtain⟨B,b,hb,h₂,rfl⟩:=hy
 have hh:Ideal.Quotient.mk (RingHom.ker φ) B=Ideal.Quotient.mk _ A:=
  Ideal.Quotient.eq.mpr (by rw[RingHom.mem_ker,map_sub,hb,sub_self])
 rw[hh] at h₂
 rw[h₁.unique h₂ hm]
theorem near(hx:Depth φ u (φ P) m)(hm:Marked (RingHom.ker φ) u):
  Near φ u n P↔n≤m:=by
 obtain⟨A,a,ha,h₁,rfl⟩:=hx
 have hh:Ideal.Quotient.mk (RingHom.ker φ) A=Ideal.Quotient.mk _ P:=
  Ideal.Quotient.eq.mpr (by rw[RingHom.mem_ker,map_sub,ha,sub_self])
 rw[hh] at h₁
 constructor
 · rintro hp
   obtain⟨B,hB,C₀,hC,rfl⟩:=Submodule.mem_sup.mp hp
   have he:Ideal.Quotient.mk (RingHom.ker φ) C₀=Ideal.Quotient.mk _ (B+C₀):=by
    rw[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hB,zero_add]
   have hn:C₀≠0:=fun he'=>h₁.ne hm (by rw[←he,he',map_zero])
   obtain⟨b,hb⟩:=Stem.of_ne (around_ne u hn)
   have h':=h₁.bound hm he hb
   have hn':n≤b.degree:=le_of_not_gt fun h=>hb.nonzero (in_thick.mp hC _ h)
   exact hn'.trans (le_of_not_gt fun h=>h'.not_gt (Finsupp.DegLex.lt_iff.mpr (.inl h)))
 intro hn
 obtain⟨Q,hQ,hq⟩:=h₁.2
 have h₀:=RingHom.mem_ker.mp (Ideal.Quotient.eq.mp hQ)
 rw[map_sub,sub_eq_zero] at h₀
 exact near_of_equal h₀.symm (thick_anti u hn hq.thick)
end Depth
end Aster71.Gauge
end
end
/- AsterGaugeFraction71 -/
section
/-! Extend intrinsic order to rational functions by clearing a common denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Depth.plus(hx:Depth φ u x m)(hy:Depth φ u y n)(hz:Depth φ u (x+y) i)
  (hm:Marked (RingHom.ker φ) u):min m n≤ i:=by
 obtain⟨A,hA⟩:∃A,φ A=x:=by obtain⟨A,_,ha,_⟩:=hx;exact⟨A,ha⟩
 obtain⟨B,hB⟩:∃B,φ B=y:=by obtain⟨B,_,hb,_⟩:=hy;exact⟨B,hb⟩
 subst x y
 rw[←map_add] at hz
 exact(hz.near hm).mp (Ideal.add_mem _ ((hx.near hm).mpr (min_le_left _ _))
  ((hy.near hm).mpr (min_le_right _ _)))
def RationalDepth(φ:MvPolynomial Coord E →+* Φ)(u:Coord→E)(x:Φ)(α:ℚ):=
 ∃y m n,Depth φ u (x*y) m∧Depth φ u y n∧α=(m:ℚ)-n
theorem Depth.rational(hx:Depth φ u x m):RationalDepth φ u x m:=
 ⟨1,m,0,by rw[mul_one];exact hx,Depth.one ..,by simp⟩
namespace RationalDepth
theorem exists_at(hm:Marked (RingHom.ker φ) u)(hφ:Fractions φ)(hx:x≠0):
  ∃α,RationalDepth φ u x α:=by
 obtain⟨A,B,hb,he⟩:=hφ x
 obtain⟨m,hm₁⟩:=Depth.exists_at hm (show φ A≠0 by rw[he];exact mul_ne_zero hx hb)
 obtain⟨n,hn⟩:=Depth.exists_at hm hb
 rw[he] at hm₁
 exact⟨_,_,m,n,hm₁,hn,rfl⟩
theorem integral(hx:RationalDepth φ u x α):∃i:ℤ,α=i:=by
 obtain⟨_,m,n,_,_,rfl⟩:=hx
 exact⟨(m:ℤ)-n,by push_cast;rfl⟩
theorem same(hx:RationalDepth φ u x α)(hy:RationalDepth φ u x β)
  (hm:Marked (RingHom.ker φ) u):α=β:=by
 obtain⟨s,m,n,h₀,h₁,rfl⟩:=hx
 obtain⟨t,i,j,h₂,h₃,rfl⟩:=hy
 have h:=h₀.mul h₃
 rw[mul_right_comm] at h
 have he:=h.same (h₂.mul h₁) hm
 have h':(m:ℚ)+j=i+n:=by exact_mod_cast he
 linarith
theorem mul(hx:RationalDepth φ u x α)(hy:RationalDepth φ u y β):
  RationalDepth φ u (x*y) (α+β):=by
 obtain⟨s,m,n,h₀,h₁,rfl⟩:=hx
 obtain⟨t,i,j,h₂,h₃,rfl⟩:=hy
 refine⟨s*t,m+i,n+j,?_,h₁.mul h₃,by push_cast;ring⟩
 rw[mul_mul_mul_comm]
 exact h₀.mul h₂
theorem plus(hx:RationalDepth φ u x α)(hy:RationalDepth φ u y β)
  (hz:RationalDepth φ u (x+y) γ)(hm:Marked (RingHom.ker φ) u):min α β≤γ:=by
 obtain⟨s,m,n,h₀,h₁,rfl⟩:=hx
 obtain⟨t,i,j,h₂,h₃,rfl⟩:=hy
 obtain⟨w,k,l,h₄,h₅,rfl⟩:=hz
 have hh:=h₄.mul (h₁.mul h₃)
 rw[show(x+y)*w*(s*t)=x*s*(t*w)+y*t*(s*w) by ring] at hh
 have he:=(h₀.mul (h₃.mul h₅)).plus (h₂.mul (h₁.mul h₅)) hh hm
 rcases min_le_iff.mp he with h|h
 · refine min_le_of_left_le ?_
   have:(m:ℚ)+(j+l)≤k+(n+j):=by exact_mod_cast h
   linarith
 refine min_le_of_right_le ?_
 have:(i:ℚ)+(n+l)≤k+(n+j):=by exact_mod_cast h
 linarith
end RationalDepth
end Aster71.Gauge
end
end
/- AsterGaugeLocal71 -/
section
/-! Intrinsic order at a smooth sample is a discrete valuation on the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
structure Local(v:Scale Φ) (φ:MvPolynomial Coord E →+* Φ) (u:Coord→E):Prop where
 marked:Marked (RingHom.ker φ) u
 exact_order:∀x n,Depth φ u x n→v.val x=n
theorem has_local(hφ:Fractions φ)(hm:Marked (RingHom.ker φ) u):
  ∃v,Local v φ u:=by
 have ht (x:Φ):∃α,(x=0→α=0)∧(x≠0→RationalDepth φ u x α):=by
  by_cases hx:x=0
  · exact⟨0,fun _=>rfl,fun h=>(h hx).elim⟩
  obtain⟨α,ha⟩:=RationalDepth.exists_at hm hφ hx
  exact⟨α,fun h=>(hx h).elim,fun _=>ha⟩
 choose w hw₀ hw using ht
 have hi (x:Φ):∃i:ℤ,w x=i:=by
  by_cases hx:x=0
  · exact⟨0,by rw[hw₀ x hx,Int.cast_zero]⟩
  exact(hw x hx).integral
 let v:Scale Φ:={
  val:=w
  integral:=hi
  times:=fun x y hx hy=>
   (hw _ (mul_ne_zero hx hy)).same ((hw x hx).mul (hw y hy)) hm
  plus:=fun x y hx hy hxy=>(hw x hx).plus (hw y hy) (hw _ hxy) hm }
 exact⟨v,hm,fun x _ h=>(hw x (h.ne hm)).same h.rational hm⟩
namespace Local
theorem order(hv:Local v φ u)(hn:φ P≠0):∃m:ℕ,v.val (φ P)=m∧Near φ u m P:=by
 obtain⟨m,hm⟩:=Depth.exists_at hv.marked hn
 exact⟨m,hv.exact_order _ _ hm,(hm.near hv.marked).mpr le_rfl⟩
theorem iff_near(hv:Local v φ u):Holds v (φ P) n↔Near φ u n P:=by
 by_cases hn:φ P=0
 · exact iff_of_true (fun he=>(he hn).elim)
    (Ideal.mem_sup_left (RingHom.mem_ker.mpr hn))
 obtain⟨m,hm⟩:=Depth.exists_at hv.marked hn
 rw[hm.near hv.marked,Holds,hv.exact_order _ _ hm]
 simp[hn]
theorem positive(hv:Local v φ u)(P:MvPolynomial Coord E):Holds v (φ P) 0:=by
 intro hn
 obtain⟨m,he,_⟩:=hv.order hn
 rw[he]
 positivity
theorem unit(hv:Local v φ u)(hn:φ P≠0)(hu:MvPolynomial.eval u P≠0):v.val (φ P)=0:=by
 obtain⟨m,he,hm⟩:=hv.order hn
 rw[he]
 suffices m=0 by simp[this]
 by_contra h
 have ht:P∈thick u 1:=
  (sup_le hv.marked.incident (thick_anti u (Nat.pos_of_ne_zero h))) hm
 rw[thick_one,aeval_eq_eval] at ht
 exact hu ht
end Local
end Aster71.Gauge
end
end
/- AsterGaugePreserve71 -/
section
/-! A tangent polynomial derivation preserves the discrete order even on fractions. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Local
theorem polynomial_derivative(hv:Local v φ u)
  (hd:∀P,δ (φ P)=φ (D P))(ht:∀n,Tangent D (thick u n))
  (hn:φ P≠0):Holds v (δ (φ P)) (v.val (φ P)):=by
 obtain⟨m,he,hm⟩:=hv.order hn
 obtain⟨A,hA,B,hB,heq⟩:=Submodule.mem_sup.mp hm
 rw[he,←heq,map_add,RingHom.mem_ker.mp hA,zero_add,hd,hv.iff_near]
 exact Ideal.mem_sup_right (ht m _ hB)
theorem steady(hv:Local v φ u)(hφ:Fractions φ)
  (hd:∀P,δ (φ P)=φ (D P))(ht:∀n,Tangent D (thick u n)):
  Steady v δ:=by
 intro x q hx hn
 have hx':x≠0:=fun he=>hn (by rw[he,map_zero])
 obtain⟨A,B,hb,he⟩:=hφ x
 have ha:φ A≠0:=by rw[he];exact mul_ne_zero hx' hb
 have h₁:=hv.polynomial_derivative hd ht ha
 have h₂:=hv.polynomial_derivative hd ht hb
 rw[show v.val (φ A)=v.val x+v.val (φ B) by rw[he,v.times _ _ hx' hb]] at h₁
 have h₃:=h₁.sub ((Holds.self v x).mul h₂)
 rw[he,δ.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left] at h₃
 have h₄:=h₃ (mul_ne_zero hb hn)
 rw[v.times _ _ hb hn] at h₄
 linarith only[hx hx',h₄]
theorem constant{φ:MvPolynomial Coord E →ₐ[E] Φ}
  (hv:Local v φ.toRingHom u)(a:E):Holds v (algebraMap E Φ a) 0:=by
 rw[←φ.commutes]
 exact hv.positive _
theorem germ{φ:MvPolynomial Coord E →ₐ[E] Φ}
  (hv:Local v φ.toRingHom u)(hx:x∈Sprig.germ φ u n):Holds v x n:=by
 obtain⟨A,hA,rfl⟩:=hx
 exact hv.iff_near.mpr (Ideal.mem_sup_right hA)
end Local
end Aster71.Gauge
end
end
/- AsterGaugeTriangle71 -/
section
/-! Transfer the integer contact triangle on a rational label polynomial to a weighted Gauss order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
open Sprig Banner
def slanted(φ:MvPolynomial Coord E →ₐ[E] Φ)(u:Coord→E)
  (μ τ:ℚ)(z:Φ)(h:Polynomial Φ):=
 ∀i j:ℕ,j+μ*i<μ*τ→h∈touch φ u z i (j+1)
theorem Scale.whole(hv:0≤v.val x):∃i:ℕ,v.val x=i:=by
 obtain⟨m,hm⟩:=v.integral x
 rw[hm] at hv ⊢
 have he:0≤m:=by exact_mod_cast hv
 exact⟨m.toNat,by exact_mod_cast (Int.toNat_of_nonneg he).symm⟩
theorem Local.roof(hv:Local v φ.toRingHom u)(hh:h≠0)
  (hp:h∈Banner.roof φ l a b n):0≤score v 0 h:=by
 refine le_score hh fun i=> ?_
 obtain⟨P,_,he⟩:=(mem_palette.mp hp).2 i
 rw[zero_mul,sub_zero,←he]
 exact hv.positive _
theorem Local.sloped(hv:Local v φ.toRingHom u)(hz:Holds v z 0)
  (hh:h≠0)(hu:0≤score v 0 h)(hs:slanted φ u μ τ z h):
  μ*τ≤score v μ (taylor z h):=by
 refine le_score (taylor_ne z hh) fun i hi=> ?_
 have h₁:=hu.trans ((translate_plain hz hh).trans (v.plain _ i hi))
 obtain⟨j,hj⟩:=Scale.whole h₁
 rw[hj,sub_le_iff_le_add]
 by_contra! he
 have h₂:=hv.germ (touch_iff.mp (hs i j he)) hi
 rw[hj] at h₂
 exact_mod_cast (Nat.not_succ_le_self j) (by exact_mod_cast h₂:j+1≤j)
theorem slant_index{g h r e ε:ℕ}(hκ:0<κ)(hg:(g:ℚ)≤κ)(hh:(h:ℚ)≤κ*μ)
  (hμ:0≤μ)(hr:κ*(μ*τ)<r+1)(he:ε*(μ*τ)≤e)
  (ht:j+μ*i<μ*τ):g*j+h*i≤r∧ε*j≤e:=by
 have h₁:=mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg j)
 have h₂:=mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg i)
 have h₃:=mul_lt_mul_of_pos_left ht hκ
 have h₄:(g:ℚ)*j+h*i<r+1:=by linarith only[h₁,h₂,h₃,hr]
 have h₅:(ε:ℚ)*j≤e:=(mul_le_mul_of_nonneg_left
  ((le_add_of_nonneg_right (mul_nonneg hμ (Nat.cast_nonneg i))).trans ht.le)
   (Nat.cast_nonneg ε)).trans he
 exact⟨Nat.le_of_lt_succ (by exact_mod_cast h₄),by exact_mod_cast h₅⟩
end Aster71.Gauge
end
end
/- AsterGaugeAlgebraic71 -/
section
/-! The sample valuation is trivial on every nonzero element algebraic over the base. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Local
theorem scalar(hv:Local v φ.toRingHom u){a:E}(ha:a≠0):
  v.val (algebraMap E Φ a)=0:=by
 have hn:algebraMap E Φ a≠0:=(map_ne_zero_iff _ (algebraMap E Φ).injective).mpr ha
 rw[←φ.commutes] at hn ⊢
 exact hv.unit (P:=MvPolynomial.C a) hn (by rw[MvPolynomial.eval_C];exact ha)
theorem alg_upper(hv:Local v φ.toRingHom u)(hx:IsAlgebraic E x)(hn:x≠0):
  v.val x≤0:=by
 by_contra! hp
 let p:=minpoly E x
 let t (j:ℕ):=algebraMap E Φ (p.coeff j)*x^j
 let I:=range (p.natDegree+1)
 have he: ∑j∈I,t j=0:=by
  rw[←minpoly.aeval E x,Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
 have hh:Above v (∑j∈I,t j) 0:=by rw[he];exact fun h=>(h rfl).elim
 have ht (j) (_:j∈I) (hj:j≠0):Above v (t j) 0:=by
  intro hne
  exact(show(0:ℚ)<0+j*v.val x by have:=Nat.pos_of_ne_zero hj;positivity).trans_le
   (((hv.constant _).mul ((Holds.self v x).pow j)) hne)
 have h₀:(0:ℕ)∈I:=mem_range.mpr (Nat.succ_pos _)
 have h₁:=Above.single h₀ hh ht
 have hc:p.coeff 0≠0:=minpoly.coeff_zero_ne_zero hx.isIntegral hn
 unfold t at h₁
 rw[pow_zero,mul_one] at h₁
 have h₂:=h₁ ((map_ne_zero_iff _ (algebraMap E Φ).injective).mpr hc)
 rw[hv.scalar hc] at h₂
 exact lt_irrefl _ h₂
theorem algebraic(hv:Local v φ.toRingHom u)(hx:IsAlgebraic E x)(hn:x≠0):
  v.val x=0:=by
 have hi:=hv.alg_upper hx.inv (inv_ne_zero hn)
 have he:=v.times _ _ hn (inv_ne_zero hn)
 rw[mul_inv_cancel₀ hn,v.one] at he
 linarith only[he,hi,hv.alg_upper hx hn]
end Local
end Aster71.Gauge
end
end
/- AsterGaugeChoice71 -/
section
/-! Outside the label roots one of the two aggregate resultants carries the assigned charge. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def Guarded(E:Type)[Field E][Algebra E Φ](δ:Derivation ℤ Φ Φ)
  (h:Polynomial Φ)(a:ℕ):=
 ∀f∈parts h,coeffDer δ f=0→a<copies h f→ ∀i,IsAlgebraic E (f.coeff i)
theorem alg_eval(hf:∀i,IsAlgebraic E (f.coeff i))(hz:IsAlgebraic E z):
  IsAlgebraic E (f.eval z):=by
 rw[Polynomial.eval_eq_sum_range]
 exact(IsIntegral.sum _ fun i _=>
  ((hf i).isIntegral.mul (hz.isIntegral.pow i))).isAlgebraic
theorem Local.no_gain(hv:Local v φ.toRingHom u)(hz:IsAlgebraic E z)
  (hμ:0<μ)(hf:f≠0)(he:f.eval z≠0)
  (ha:∀i,IsAlgebraic E (f.coeff i)):lift v μ z f≤0:=by
 have hu:0≤score v 0 f:=by
  refine le_score hf fun i hi=> ?_
  rw[hv.algebraic (ha i) hi,zero_mul,sub_zero]
 have he₀:(taylor z f).coeff 0≠0:=by rw[taylor_coeff_zero];exact he
 have hh:=v.le_cost μ he₀
 rw[taylor_coeff_zero,hv.algebraic (alg_eval ha hz) he,Nat.cast_zero,mul_zero,add_zero] at hh
 exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh.trans hu)) hμ.le
theorem Local.choice(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:Guarded E δ h a)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  Holds v (collision h l) (μ*τ*(τ-a))∨Holds v (moving δ h l (a+1)) ((a+1:ℚ)^2):=by
 by_cases ht:free v μ z h a
 · exact Or.inl (retained ht hz hμ hh hl hu ha hl' (hv.sloped hz hh hu hs))
 unfold free at ht
 push Not at ht
 obtain⟨f,hf,hg,hb⟩:=ht
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
 right
 simpa only[Nat.cast_add,Nat.cast_one] using
  moving_gain hd hz hc hμ hu hh hf hl hg (show a+1≤copies h f from hb) hd'
end Aster71.Gauge
end
end
/- AsterDeckBase71 -/
section
/-! Two simultaneous degree caps on representatives in the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
def sheet(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)(a b:ℕ):
  Submodule E Φ where
 carrier:={x | ∃P,WeightCap w₁ a P∧WeightCap w₂ b P∧φ P=x}
 zero_mem':=⟨0,WeightCap.zero,WeightCap.zero,map_zero _⟩
 add_mem':=by
  rintro _ _ ⟨P,h₀,h₁,rfl⟩ ⟨Q,h₂,h₃,rfl⟩
  exact⟨P+Q,h₀.add h₂,h₁.add h₃,map_add ..⟩
 smul_mem':=by
  rintro x _ ⟨P,h₀,h₁,rfl⟩
  refine⟨MvPolynomial.C x*P,h₀.scal _,h₁.scal _,?_⟩
  rw[map_mul,Algebra.smul_def]
  exact congrArg (· * φ P) (φ.commutes x)
theorem frame:x∈sheet φ B₀.S B₀.T a b↔ ∃P∈B₀.frame E a b,φ P=x:=by
 constructor
 · rintro ⟨P,h₁,h₂,rfl⟩
   exact⟨P,B₀.mem_frame.mpr ⟨h₁,h₂⟩,rfl⟩
 rintro ⟨P,hP,rfl⟩
 exact⟨P,(B₀.mem_frame.mp hP).1,(B₀.mem_frame.mp hP).2,rfl⟩
theorem wider(ha:a≤c)(hb:b≤d):sheet φ w₁ w₂ a b≤sheet φ w₁ w₂ c d:=by
 rintro _ ⟨P,h₁,h₂,rfl⟩
 exact⟨P,h₁.mono ha,h₂.mono hb,rfl⟩
theorem one(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)(a b:ℕ):
  (1:Φ)∈sheet φ w₁ w₂ a b:=
 ⟨1,WeightCap.one.mono (Nat.zero_le _),WeightCap.one.mono (Nat.zero_le _),map_one _⟩
theorem combine(hx:x∈sheet φ w₁ w₂ a b)(hy:y∈sheet φ w₁ w₂ c d):
  x*y∈sheet φ w₁ w₂ (a+c) (b+d):=by
 obtain⟨P,h₁,h₂,rfl⟩:=hx
 obtain⟨Q,h₃,h₄,rfl⟩:=hy
 exact⟨P*Q,h₁.mul h₃,h₂.mul h₄,map_mul ..⟩
theorem mul(hS:S≤sheet φ w₁ w₂ a b)(hT:T≤sheet φ w₁ w₂ c d):
  S*T≤sheet φ w₁ w₂ (a+c) (b+d):=
 Submodule.mul_le.mpr fun _ hx _ hy=>combine (hS hx) (hT hy)
theorem pow(hS:S≤sheet φ w₁ w₂ a b)(n:ℕ):
  S^n≤sheet φ w₁ w₂ (n*a) (n*b):=by
 induction n with
 | zero=>rw[pow_zero];exact Submodule.one_le.mpr (one ..)
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact mul ih hS
theorem prod{ι:Type}{I:Finset ι}{S:ι→ Submodule E Φ}{a b:ι→ℕ}
  (hS:∀i∈I,S i≤sheet φ w₁ w₂ (a i) (b i)):
  (∏i∈I,S i)≤sheet φ w₁ w₂ (∑i∈I,a i) (∑i∈I,b i):=by
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty];exact Submodule.one_le.mpr (one ..)
 | @insert i I hi ih=>
  rw[prod_insert hi,sum_insert hi,sum_insert hi]
  exact mul (hS i (mem_insert_self ..)) (ih fun j hj=>hS j (mem_insert_of_mem hj))
end Aster71.Deck
end
end
/- AsterDeckClear71 -/
section
/-! A single polynomial denominator clears any finite family with a fixed loss in both weights. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Loom
theorem available(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)
  (P:MvPolynomial Coord E):∃c,φ P∈sheet φ w₁ w₂ c c:=
 ⟨max (weightedTotalDegree w₁ P) (weightedTotalDegree w₂ P),P,
  cap_equiv.mp (le_max_left ..),cap_equiv.mp (le_max_right ..),rfl⟩
def Clears(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)(S:Submodule E Φ):=
 ∃c z,z≠0∧z∈sheet φ w₁ w₂ c c∧ ∀x∈S,z*x∈sheet φ w₁ w₂ c c
theorem clears_single(hφ:Fractions φ.toRingHom)(x:Φ):
  Clears φ w₁ w₂ (Submodule.span E {x}):=by
 obtain⟨P,Q,hQ,he⟩:=hφ x
 change φ P=x*φ Q at he
 obtain⟨a,hp⟩:=available φ w₁ w₂ P
 obtain⟨b,hq⟩:=available φ w₁ w₂ Q
 refine⟨a+b,φ Q,hQ,wider (Nat.le_add_left ..) (Nat.le_add_left ..) hq,?_⟩
 intro y hy
 obtain⟨r,rfl⟩:=Submodule.mem_span_singleton.mp hy
 rw[mul_smul_comm,mul_comm,←he]
 exact Submodule.smul_mem _ _ (wider (Nat.le_add_right ..) (Nat.le_add_right ..) hp)
theorem Clears.sup(hS:Clears φ w₁ w₂ S)(hT:Clears φ w₁ w₂ T):
  Clears φ w₁ w₂ (S⊔T):=by
 obtain⟨a,x,hx,ha,hs⟩:=hS
 obtain⟨b,y,hy,hb,ht⟩:=hT
 refine⟨a+b,x*y,mul_ne_zero hx hy,combine ha hb,?_⟩
 intro z hz
 obtain⟨r,hr,s,hs',rfl⟩:=Submodule.mem_sup.mp hz
 rw[mul_add,mul_right_comm x y r,mul_assoc x y s]
 exact add_mem (combine (hs _ hr) hb) (combine ha (ht _ hs'))
theorem clears(hφ:Fractions φ.toRingHom)(hs:S.FG):Clears φ w₁ w₂ S:=by
 exact Submodule.fg_induction (motive:=fun S _=>Clears φ w₁ w₂ S)
  (clears_single hφ) (fun _ _ _ _ hx hy=>hx.sup hy) S hs
theorem finite_spread(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):
  (spread E h).FG:=by
 refine(Submodule.fg_span_singleton _).mul ?_
 generalize parts h=I
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty,Submodule.one_eq_span];exact Submodule.fg_span_singleton _
 | @insert f I hi ih=>
  rw[prod_insert hi]
  exact((Submodule.fg_span (Finsupp.finite_range f.coeff)).pow _).mul ih
end Aster71.Deck
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterDeckAsymptotic71 -/
section
/-! Clearing reduced coefficient spaces before taking arbitrary powers costs only an additive constant. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
def Asymptotic(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)(a b:ℕ)
  (S:Submodule E Φ):=
 ∃y c,y≠0∧ ∀n,∀x∈S^n,y*x∈sheet φ w₁ w₂ (n*a+c) (n*b+c)
theorem Asymptotic.of_bound(h:S≤sheet φ w₁ w₂ a b):Asymptotic φ w₁ w₂ a b S:=
 ⟨1,0,one_ne_zero,fun n x hx=>by rw[one_mul,add_zero,add_zero];exact pow h n hx⟩
theorem bound_supplied(h:T≤sheet φ w₁ w₂ a b)(hu:∀x∈U,z*x∈sheet φ w₁ w₂ c d)
  (hx:x∈T*U):z*x∈sheet φ w₁ w₂ (a+c) (b+d):=by
 refine Submodule.mul_induction_on hx (fun t ht u hu'=> ?_) (fun p q hp hq=> ?_)
 · rw[mul_left_comm z t]
   exact combine (h ht) (hu u hu')
 rw[mul_add]
 exact add_mem hp hq
theorem Asymptotic.of_reduction(hφ:Fractions φ.toRingHom)(hS:S.FG)
  (hs:Reduces S T)(h:T≤sheet φ w₁ w₂ a b)(hx:x∈T)(hn:x≠0):
  Asymptotic φ w₁ w₂ a b S:=by
 obtain⟨d,hd,he⟩:=hs.clear hx hn
 obtain⟨c,z,hz,_,hu⟩:=clears (w₁:=w₁) (w₂:=w₂) hφ (hS.pow d)
 refine⟨z*x^d,c,mul_ne_zero hz hd,fun n y hy=> ?_⟩
 rw[mul_assoc]
 exact bound_supplied (pow h n) hu (he n y hy)
theorem Asymptotic.mul(hx:Asymptotic φ w₁ w₂ a b S)(hy:Asymptotic φ w₁ w₂ c d T):
  Asymptotic φ w₁ w₂ (a+c) (b+d) (S*T):=by
 obtain⟨x,p,hx,hs⟩:=hx
 obtain⟨y,q,hy,ht⟩:=hy
 refine⟨x*y,p+q,mul_ne_zero hx hy,fun n z hz=> ?_⟩
 rw[mul_pow] at hz
 rw[Nat.mul_add,Nat.mul_add,add_add_add_comm (n*a),add_add_add_comm (n*b)]
 refine Submodule.mul_induction_on hz (fun s hs' t ht'=> ?_) (fun i j hi hj=> ?_)
 · rw[mul_mul_mul_comm]
   exact combine (hs _ _ hs') (ht _ _ ht')
 rw[mul_add]
 exact add_mem hi hj
theorem Asymptotic.pow(hx:Asymptotic φ w₁ w₂ a b S)(n:ℕ):
  Asymptotic φ w₁ w₂ (n*a) (n*b) (S^n):=by
 obtain⟨x,p,hx,hs⟩:=hx
 refine⟨x,p,hx,fun j y hy=> ?_⟩
 rw[←pow_mul,mul_comm n j] at hy
 rw[←mul_assoc j,←mul_assoc j n b]
 exact hs _ _ hy
theorem asymptotic_spread(hφ:Fractions φ.toRingHom)(hh:h≠0)
  (hp:cloud E h≤sheet φ w₁ w₂ a b):
  Asymptotic φ w₁ w₂ a b (spread E h):=
 Asymptotic.of_reduction hφ (finite_spread _ _) (tight _ _) hp
  (cloud_coeff E _ h.natDegree) (leadingCoeff_ne_zero.mpr hh)
end Aster71.Deck
end
end
/- AsterDeckCount71 -/
section
/-! The local order of every nonzero section is summable over any regular subset. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
structure Setting(B₀:Box Coord) (H:MvPolynomial Coord E)
  (φ:MvPolynomial Coord E →ₐ[E] Φ)(b₀ u₀ l₀:ℕ)
  (I₀:Finset J)(j₀:J→ Coord→E)(v₀:J→ Scale Φ)(A₀ C₀:ℚ):Prop where
 size:0<l₀
 model:Census.Model B₀ H b₀ u₀
 scene:Box.Scene B₀ H I₀ j₀ (fun _=>1) (A₀/(l₀:ℚ)^2) C₀
 ker:RingHom.ker φ.toRingHom=Ideal.span {H}
 points:∀z∈I₀,Local (v₀ z) φ.toRingHom (j₀ z)
theorem Setting.order_bound(hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hp:x∈sheet φ B₀.S B₀.T a b)(hx:x≠0)(hs:I₁⊆I₀):
  (∑z∈I₁,(v₀ z).val x)≤A₀/720*charge B₀ l₀ b₀ u₀ a b:=by
 obtain⟨P,hP,rfl⟩:=frame.mp hp
 have hn:φ.toRingHom P≠0:=hx
 have hn':P∉Ideal.span {H}:=by
  rw[←hb.ker,RingHom.mem_ker]
  exact hn
 have ho:=fun z (hz:z∈I₀)=>(hb.points z hz).order hn
 choose! m hm he using ho
 unfold Near at he
 rw[hb.ker] at he
 have hu:=hb.scene.proper hn' hP (hb.model.cost a b) he
 simp only[mul_one,Nat.cast_sum,renormalize hb.size] at hu
 calc
  _= ∑z∈I₁,(m z:ℚ):=Finset.sum_congr rfl fun z hz=>hm z (hs hz)
  _≤ ∑z∈I₀,(m z:ℚ):=Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>by positivity)
  _≤_:=hu
theorem coefficient_le{a b c d:ℚ}(h:∀n:ℕ,c+n*a≤n*b+d):a≤b:=by
 by_contra! hr
 obtain⟨n,hn⟩:=exists_nat_gt ((d-c)/(a-b))
 rw[div_lt_iff₀ (sub_pos.mpr hr)] at hn
 linarith only[h n,hn]
end Aster71.Deck
end
end
/- AsterDeckTrail71 -/
section
/-! Subtracting the multiplicity against both resultant factors bounds the total moving cost. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
theorem trail_sum(hl:h.natDegree≤l)(δ:Derivation ℤ Φ Φ)(a s k:ℕ):
  (∑f∈parts h,f.natDegree*quota δ h k f*(a+copies h f*s))≤l*a+(k*l)*s:=by
 calc
  _≤ ∑f∈parts h,copies h f*f.natDegree*(a+k*s):=by
   refine Finset.sum_le_sum fun f _=> ?_
   obtain⟨hm,hk⟩:=quota_le δ h k f
   rw[mul_add,mul_add]
   refine Nat.add_le_add ?_ ?_
   · rw[mul_comm f.natDegree]
     exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
   calc
    _=copies h f*f.natDegree*(quota δ h k f*s):=by ring
    _≤_:=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
  _=h.natDegree*(a+k*s):=by rw[←Finset.sum_mul,budget]
  _≤l*(a+k*s):=Nat.mul_le_mul_right _ hl
  _=_:=by ring
theorem trail_cost(hl:h.natDegree≤l)(k:ℕ)
  (hg:∀n,cloud E (turn δ n h)≤sheet φ w₁ w₂ (a+n*s) (b+n*t)):
  trail E δ h k≤sheet φ w₁ w₂ (l*a+(k*l)*s) (l*b+(k*l)*t):=by
 exact(prod (I:=parts h) (fun f _=>pow (hg (copies h f)) (f.natDegree*quota δ h k f))).trans
  (wider (trail_sum hl δ a s k) (trail_sum hl δ b t k))
theorem moving_cost(hφ:Fractions φ.toRingHom)(hh:h≠0)(hl:h.natDegree≤l)(k:ℕ)
  (hp:cloud E h≤sheet φ w₁ w₂ a b)
  (hg:∀n,cloud E (turn δ n h)≤sheet φ w₁ w₂ (a+n*s) (b+n*t)):
  Asymptotic φ w₁ w₂ (2*l*a+(k*l)*s) (2*l*b+(k*l)*t)
   (spread E h^l*trail E δ h k):=by
 rw[show 2*l*a+(k*l)*s=l*a+(l*a+(k*l)*s) by ring,
  show 2*l*b+(k*l)*t=l*b+(l*b+(k*l)*t) by ring]
 exact((asymptotic_spread hφ hh hp).pow l).mul
  (Asymptotic.of_bound (trail_cost hl k hg))
end Aster71.Deck
end
end
/- AsterDeckPairs71 -/
section
/-! Two aggregate resultants charge the samples that are not constant label roots. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
def ticket(B₀:Box Coord)(l₀ b₀ u₀:ℕ)(A₀:ℚ)(a b:ℕ):=
 A₀/720*charge B₀ l₀ b₀ u₀ a b
def toll(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(k+1:ℚ)*l*N)/(k+1:ℚ)^2
end Aster71.Deck
end
end
/- AsterDeckShift71 -/
section
/-! One partial clears the differential equation for each successive coefficient derivative. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
variable{d₀:Derivation ℤ E E}
open Koala73.Loom
theorem main_cap(hB:B₀.Standard)(hp:h∈Banner.roof φ l a b n):
  cloud E h≤sheet φ B₀.S B₀.T a b:=by
 rw[hB.first,hB.second]
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 refine⟨P,fun x hx=> ?_,fun x hx=> ?_,he⟩
 · rw[←Finsupp.degree_eq_weight_one]
   exact(Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
 exact(Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).2.1
theorem last_cap(hp:h∈Banner.roof φ l a b (n+1)):
  cloud E h≤sheet φ Banner.scale Banner.scale n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 have hv:WeightCap Banner.scale n P:=fun x hx=>
  Nat.le_of_lt_succ (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).2.2
 exact⟨P,hv,hv,he⟩
def shift(d₀:Derivation ℤ E E)(H:MvPolynomial Coord E):=
 Implicit.delta d₀ (after 3) H 3
def Follows(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (d₀:Derivation ℤ E E)(δ:Derivation ℤ Φ Φ):=
 ∀P,δ (φ P)=φ (shift d₀ H P)
theorem Follows.constant(hd:Follows φ H d₀ δ){e:E}(he:d₀ e=0):
  δ (algebraMap E Φ e)=0:=by
 rw[←φ.commutes,show algebraMap E (MvPolynomial Coord E) e=MvPolynomial.C e by rfl,hd,shift,Implicit.delta,dr_C,he,map_zero,mul_zero,map_zero]
theorem shift_site(ha:Aligned d₀ u 3)(he:MvPolynomial.eval u H=0)(m:ℕ):
  Tangent (shift d₀ H) (thick u m):=by
 have hi:∀j:Coord,j≠3→MvPolynomial.eval u (after 3 j)=d₀ (u j):=by
  simpa only[freeze_full] using ha.trimmed
 refine Tangent.thickened (d:=d₀) (A:=pderiv 3 H) (V:=Implicit.W d₀ (after 3) H 3) ?_ m
 intro j
 by_cases hj:j=3
 · subst j
   rw[Implicit.W,ite_eq_left rfl,MvPolynomial.eval_sub,MvPolynomial.eval_mul,Implicit.correction d₀ _ _ _ u hi he]
   ring
 rw[Implicit.W,ite_eq_right hj,sub_zero,MvPolynomial.eval_mul,hi j hj]
theorem Follows.growth(hd:Follows φ H d₀ δ)(hB:B₀.Standard)(hH:Law H 3 b₀ u₀)
  (hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hp:cloud E h≤sheet φ B₀.S B₀.T a b)(n:ℕ):
  cloud E (turn δ n h)≤sheet φ B₀.S B₀.T (a+n*s) (b+n*t):=by
 rw[hB.first,hB.second] at hp ⊢
 refine cloud_le.mpr fun i=> ?_
 rw[turn_coeff]
 induction n with
 | zero=>simpa using hp (cloud_coeff E h i)
 | succ n ih=>
  obtain⟨P,hP,hP',he⟩:=ih
  rw[Function.iterate_succ_apply',←he,hd,Nat.succ_mul,Nat.succ_mul,←add_assoc,←add_assoc]
  exact⟨shift d₀ H P,(Implicit.weight_delta d₀ _ _ _ (after_one 3)
   (WeightCap.of_total hH.ordinary) hP).mono (Nat.add_le_add_left (by simpa using hs) _),
   (Implicit.weight_delta d₀ _ _ _ (after_index 3) hH.index hP').mono
    (Nat.add_le_add_left ht _),rfl⟩
end Aster71.Deck
end
end
/- AsterDeckSetting71 -/
section
/-! Pass from a regular collection of jets to a single upper bound for an interpolated polynomial. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
variable{d₀:Derivation ℤ E E}
open Koala73.Loom
theorem ker_span(hp:Banner.principal φ H):
  RingHom.ker φ.toRingHom=Ideal.span {H}:=by
 ext P
 rw[RingHom.mem_ker,Ideal.mem_span_singleton]
 exact hp P
theorem has_shift(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (d₀:Derivation ℤ E E):∃δ,Follows φ H d₀ δ:=by
 refine hf.extend (D:=shift d₀ H) ?_
 rw[ker_span hp]
 refine Tangent.principal ?_
 rw[shift,Implicit.delta_Q]
 exact Ideal.zero_mem _
theorem has_setting(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hm:Census.Model B₀ H b₀ u₀)(hl:0<l₀)
  (hc:B₀.Scene H I₀ j₀ (fun _=>1) (A₀/(l₀:ℚ)^2) C₀)
  (he:∀z∈I₀,MvPolynomial.eval (j₀ z) (pderiv 3 H)≠0):
  ∃v₀,Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀:=by
 have ho (z:J) (hz:z∈I₀):∃v,Local v φ.toRingHom (j₀ z):=by
  apply has_local hf
  rw[ker_span hp]
  apply Aster71.marked hm.prime _ (he z hz)
  have hh:=hc.orders z hz
  rw[thick_one,aeval_eq_eval] at hh
  exact hh
 obtain⟨z,hz⟩:=Finset.nonempty_of_ne_empty (s:=I₀) (fun h=>by
  have ht:=hc.weight
  rw[h,sum_empty] at ht
  exact lt_irrefl _ ht)
 haveI:Nonempty (Scale Φ):=⟨(ho z hz).choose⟩
 choose! v₀ hv using ho
 exact⟨v₀,hl,hm,hc,ker_span hp,hv⟩
end Aster71.Deck
end
end
/- AsterPlaneLead71 -/
section
/-! A nonzero first derivative of a vanishing polynomial gives a leading monomial relation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
abbrev Cell(a b r:ℕ):={ij:ℕ×ℕ // ij.1*a+ij.2*b≤r}
def Prior(a b i j c d:ℕ):=
 i*a+j*b<c*a+d*b∨i*a+j*b=c*a+d*b∧i<c
def Lower(K:Type)[Field K][Algebra K Φ](x y:Φ)(a b c d:ℕ):=
 Submodule.span K {z | ∃i j,Prior a b i j c d∧z=x^i*y^j}
structure Lead(K:Type) [Field K] [Algebra K Φ] (x y:Φ) (a b q c d:ℕ):Prop where
 fits:c*a+d*b≤q
 lower:x^c*y^d∈Lower K x y a b c d
def dot(x y:Φ)(i j:ℕ):Φ×Φ:=
 (x^i*y^j,x^i*(j*y^(j-1)))
def trace(K:Type)[Field K][Algebra K Φ](x y:Φ)(a b q:ℕ):=
 Submodule.span K (Set.range (fun ij:Cell a b q=>dot x y ij.val.1 ij.val.2))
theorem maximal(hb:0<b){I:Finset (Cell a b q)}(hi:I.Nonempty):
  ∃p∈I,∀t∈I,t≠p→ Prior a b t.val.1 t.val.2 p.val.1 p.val.2:=by
 let wt (t:Cell a b q):=t.val.1*a+t.val.2*b
 obtain⟨u,hu,hw⟩:=exists_max_image I wt hi
 obtain⟨p,hp,hf⟩:=exists_max_image (I.filter fun t=>wt t=wt u) (fun t=>t.val.1)
  ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
 obtain⟨hp,he⟩:=mem_filter.mp hp
 refine⟨p,hp,fun t ht hn=> ?_⟩
 rcases (hw t ht).lt_or_eq with hw'|hw'
 · exact Or.inl (hw'.trans_eq he.symm)
 refine Or.inr ⟨hw'.trans he.symm,lt_of_le_of_ne (hf t (mem_filter.mpr ⟨ht,hw'⟩)) ?_⟩
 intro h
 have h':t.val.1*a+t.val.2*b=p.val.1*a+p.val.2*b:=hw'.trans he.symm
 rw[h] at h'
 exact hn (Subtype.ext (Prod.ext h (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h'))))
theorem lead(hb:0<b)(hz:z≠0)(ht:(0,z)∈trace K x y a b q):
  ∃c d,Lead K x y a b q c d:=by
 obtain⟨v,hv⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp ht
 unfold Finsupp.sum at hv
 have hi:v.support.Nonempty:=by
  by_contra hn
  rw[Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hv
  exact hz (congrArg Prod.snd hv.symm)
 have he: ∑p∈v.support,v p•(x^p.val.1*y^p.val.2)=0:=by
  simpa only[Prod.fst_sum,Prod.smul_fst,dot] using congrArg Prod.fst hv
 obtain⟨p,hp,hh⟩:=maximal hb hi
 refine⟨p.val.1,p.val.2,p.property,?_⟩
 rw[←Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.mp hp)]
 rw[←sum_erase_add _ _ hp,add_eq_zero_iff_neg_eq] at he
 rw[←he]
 refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun t ht'=> ?_))
 obtain⟨hne,hmem⟩:=mem_erase.mp ht'
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,hh t hmem hne,rfl⟩)
end Aster71.Plane
end
end
/- AsterPlaneRows71 -/
section
/-! A single leading relation reduces all monomials to two boundary strips. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
abbrev Strips(a b c d r:ℕ):=(Fin c×Fin (r/b+1)) ⊕ (Fin (r/a+1)×Fin d)
def value(x y:Φ)(a b c d r:ℕ):Strips a b c d r→Φ:=
 Sum.elim (fun ij=>x^ij.1.val*y^ij.2.val) (fun ij=>x^ij.1.val*y^ij.2.val)
def rows(K:Type)[Field K][Algebra K Φ](x y:Φ)(a b c d r:ℕ):=
 Submodule.span K (Set.range (value x y a b c d r))
instance:Module.Finite K (rows K x y a b c d r):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem count(K:Type)[Field K][Algebra K Φ](x y:Φ)(a b c d r:ℕ):
  finrank K (rows K x y a b c d r)≤c*(r/b+1)+(r/a+1)*d:=by
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 refine(Fintype.card_range_le _).trans ?_
 simp[Strips]
theorem Prior.shift(h:Prior a b i j c d)(m n:ℕ):
  Prior a b (i+m) (j+n) (c+m) (d+n):=by
 unfold Prior at *
 simp only[add_mul]
 omega
theorem Lead.recur(h:Lead K x y a b q c d)(hc:c≤ i)(hd:d≤j)
  (V:Submodule K Φ)(hr:∀u v,Prior a b u v i j→x^u*y^v∈V):
  x^i*y^j∈V:=by
 let L:=LinearMap.mul K Φ (x^(i-c)*y^(j-d))
 have hh:Lower K x y a b c d≤V.comap L:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,v,hp,rfl⟩
  change x^(i-c)*y^(j-d)*(x^u*y^v)∈V
  rw[mul_comm,mul_mul_mul_comm,←pow_add,←pow_add]
  have ht:=hp.shift (i-c) (j-d)
  rw[Nat.add_sub_of_le hc,Nat.add_sub_of_le hd] at ht
  exact hr _ _ ht
 have hx:x^(i-c)*y^(j-d)*(x^c*y^d)∈V:=hh h.lower
 rwa[mul_comm,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hc,Nat.add_sub_of_le hd] at hx
theorem Lead.row(h:Lead K x y a b q c d)(ha:0<a)(hb:0<b)
  (hr:i*a+j*b≤r):x^i*y^j∈rows K x y a b c d r:=by
 suffices hh:∀n i j,n≤r→i*a+j*b=n→x^i*y^j∈rows K x y a b c d r from
  hh _ i j hr rfl
 intro n
 induction n using Nat.strong_induction_on with
 | ind n hn=>
  intro i
  induction i using Nat.strong_induction_on with
  | ind i hi=>
   intro j hn' he
   rcases lt_or_ge i c with hc|hc
   · have hj:j≤r/b:=(Nat.le_div_iff_mul_le hb).mpr (by omega)
     exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl
      (⟨i,hc⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩)
   rcases lt_or_ge j d with hd|hd
   · have hj:i≤r/a:=(Nat.le_div_iff_mul_le ha).mpr (by omega)
     exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr
      (⟨i,Nat.lt_succ_of_le hj⟩,⟨j,hd⟩),rfl⟩)
   refine h.recur hc hd _ fun u v hv=> ?_
   rcases hv with hlt|⟨he',hu⟩
   · exact hn _ (hlt.trans_eq he) _ _ (hlt.le.trans (he.le.trans hn')) rfl
   exact hi _ hu _ hn' (he'.trans he)
end Aster71.Plane
end
end
/- AsterPlaneProjection71 -/
section
/-! Project the polynomial and its last partial onto a plane over the other coordinates. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
def axis(φ:MvPolynomial Coord E →ₐ[E] Φ)(ι:Coord):=φ (MvPolynomial.X ι)
def outside(ι:Coord):={i:Coord | i≠ι∧i≠3}
def base(φ:MvPolynomial Coord E →ₐ[E] Φ)(ι:Coord):=
 IntermediateField.adjoin E (axis φ '' outside ι)
theorem base_axis(φ:MvPolynomial Coord E →ₐ[E] Φ){j:Coord}(hj:j∈outside ι):
  axis φ j∈base φ ι:=IntermediateField.subset_adjoin _ _ ⟨j,hj,rfl⟩
theorem base_coeff(φ:MvPolynomial Coord E →ₐ[E] Φ)
  (hι:ν ι=0)(h₃:ν 3=0)(e:E):
  φ (monomial ν e)∈base φ ι:=by
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod]
 refine(base φ ι).mul_mem ((φ.commutes e).symm ▸ (base φ ι).algebraMap_mem e) ?_
 refine(base φ ι).prod_mem fun j hj=> ?_
 rw[map_pow]
 have hn:=Finsupp.mem_support_iff.mp hj
 exact pow_mem (base_axis (ι:=ι) (j:=j) φ ⟨fun h=>hn (h.symm ▸ hι),fun h=>hn (h.symm ▸ h₃)⟩) (ν j)
theorem split_weight(hi:ι≠3)(w₁:Coord→ℕ)(ν:Coord →₀ ℕ):
  ν ι*w₁ ι+ν 3*w₁ 3≤ Finsupp.weight w₁ ν:=by
 have h:Finsupp.single ι (ν ι)+Finsupp.single 3 (ν 3)+(ν.erase 3).erase ι=ν:=by
  rw[add_assoc,add_comm (Finsupp.single 3 _),←add_assoc,
   ←Finsupp.erase_ne hi (f:=ν),Finsupp.single_add_erase,add_comm,Finsupp.single_add_erase]
 have he:=congrArg (Finsupp.weight w₁) h
 rw[map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,smul_eq_mul,smul_eq_mul] at he
 exact(Nat.le_add_right _ _).trans_eq he
theorem split_axis(φ:MvPolynomial Coord E →ₐ[E] Φ)
  (hi:ι≠3)(ν:Coord →₀ ℕ)(e:E):
  ∃k:base φ ι,
   (φ (monomial ν e),φ (pderiv 3 (monomial ν e))) =
   k•dot (axis φ ι) (axis φ 3) (ν ι) (ν 3):=by
 let P:=monomial ((ν.erase 3).erase ι) e
 have h₃:((ν.erase 3).erase ι) 3=0:=by rw[Finsupp.erase_ne hi.symm,Finsupp.erase_same]
 have hp:pderiv 3 P=0:=by simp[P,pderiv_monomial,h₃]
 have he:monomial ν e=P*(MvPolynomial.X ι^(ν ι)*MvPolynomial.X 3^(ν 3)):=by
  rw[←mul_assoc,mul_comm P,mul_comm _ (MvPolynomial.X 3^_),
   X_pow_eq_monomial,X_pow_eq_monomial]
  unfold P
  rw[monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul,
   ←Finsupp.erase_ne hi (f:=ν),Finsupp.single_add_erase,Finsupp.single_add_erase]
 refine⟨⟨φ P,base_coeff φ (Finsupp.erase_same ..) h₃ _⟩,?_⟩
 rw[he,pderiv_mul,pderiv_mul,pderiv_pow,pderiv_pow,hp]
 simp[pderiv_X,hi,dot,axis,Algebra.smul_def]
theorem into_trace(φ:MvPolynomial Coord E →ₐ[E] Φ)
  (hi:ι≠3)(hp:WeightCap w₁ r P):
  (φ P,φ (pderiv 3 P))∈trace (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) r:=by
 have he:(φ P,φ (pderiv 3 P))= ∑ν∈P.support,
   (φ (monomial ν (P.coeff ν)),φ (pderiv 3 (monomial ν (P.coeff ν)))):=by
  conv_lhs=>rw[as_sum P,map_sum,map_sum,map_sum]
  ext<;>simp[Prod.fst_sum,Prod.snd_sum]
 rw[he]
 refine Submodule.sum_mem _ fun ν hν=> ?_
 obtain⟨k,hk⟩:=split_axis φ hi ν (P.coeff ν)
 rw[hk]
 exact Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨(ν ι,ν 3),(split_weight hi w₁ ν).trans (hp ν hν)⟩,rfl⟩))
theorem exists_lead(hi:ι≠3)(hb:0<w₁ 3)(hp:WeightCap w₁ q H)
  (he:φ H=0)(hn:φ (pderiv 3 H)≠0):
  ∃c d,Lead (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) q c d:=by
 have hh:=into_trace φ hi hp
 rw[he] at hh
 exact lead hb hn hh
end Aster71.Plane
end
end
/- AsterPlaneMatroid71 -/
section
/-! Every independent coordinate hyperplane can be used for testing algebraic constancy. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
def first(φ:MvPolynomial Coord E →ₐ[E] Φ)(i:Fin 3):=axis φ i.castSucc
theorem independent(hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0):
  AlgebraicIndependent E (first φ):=by
 have he:MvPolynomial.aeval (first φ)=φ.comp (Projection.lower E):=by
  ext i
  simp[first,axis,Projection.lower]
 rw[algebraicIndependent_iff,he]
 intro F hF
 by_contra h
 have h₀:Projection.lower E F≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr h
 exact Projection.independent h₀ (Projection.lower_degree3 _)
  (show pderiv 3 H≠0 by intro e;exact hn (by rw[e,map_zero]))
  (Ideal.mem_span_singleton.mpr ((hp _).mp hF))
theorem base_eq(φ:MvPolynomial Coord E →ₐ[E] Φ)(i:Fin 3):
  base φ i.castSucc=IntermediateField.adjoin E (first φ '' ({i}ᶜ:Set (Fin 3))):=by
 unfold base
 congr 1
 ext x
 constructor
 · rintro ⟨j,hj,rfl⟩
   obtain⟨hji,hj₃⟩:=hj
   let k:Fin 3:=⟨j.val,by omega⟩
   have he:k.castSucc=j:=Fin.ext rfl
   refine⟨k,fun h=>hji (he.symm.trans (congrArg Fin.castSucc h)),?_⟩
   rw[first,he]
 rintro ⟨j,hj,rfl⟩
 exact⟨j.castSucc,⟨fun h=>hj (Fin.castSucc_injective 3 h),by fin_cases j<;>decide⟩,rfl⟩
theorem axis_trans(hi:AlgebraicIndependent E (first φ))(i:Fin 3):
  Transcendental (base φ i.castSucc) (axis φ i.castSucc):=by
 rw[base_eq,IntermediateField.transcendental_adjoin_iff]
 exact hi.transcendental_adjoin (i:=i) (by simp)
open AlgebraicIndependent in
theorem intersect{I:Type} [Nonempty I]{u:I→Φ}(hu:AlgebraicIndependent E u)
  (hz:∀i,IsAlgebraic (IntermediateField.adjoin E (u '' ({i}ᶜ:Set I))) z):
  IsAlgebraic E z:=by
 let B (i:I):=u '' ({i}ᶜ:Set I)
 have hb:(matroid E Φ).Indep (⋃ i,B i):=
  (matroid_indep_iff.mpr hu.to_subtype_range).subset
   (Set.iUnion_subset fun _=>Set.image_subset_range _ _)
 have he:(⋂ i,B i)=∅ := by
  rw[Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain⟨j,_,rfl⟩:=Set.mem_iInter.mp hx (Classical.arbitrary I)
  obtain⟨k,hk,he⟩:=Set.mem_iInter.mp hx j
  exact hk (hu.injective he)
 have hc:z∈ (matroid E Φ).closure (⋂ i,B i):=by
  rw[Matroid.closure_iInter_eq_iInter_closure_of_iUnion_indep B hb]
  refine Set.mem_iInter.mpr fun i=> ?_
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
  exact IntermediateField.isAlgebraic_adjoin_iff.mp (hz i)
 rw[he,matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty] at hc
 exact Subalgebra.isAlgebraic_of_isAlgebraic_bot hc
theorem descend(hi:AlgebraicIndependent E (first φ))
  (hz:∀i:Fin 3,IsAlgebraic (base φ i.castSucc) z):IsAlgebraic E z:=by
 exact intersect hi (fun i=>by rw[←base_eq];exact hz i)
end Aster71.Plane
end
end
/- AsterPlaneCapacity71 -/
section
/-! Over the remaining coordinates, a filtered section has at most linear dimension. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
structure Cut(φ:MvPolynomial Coord E →ₐ[E] Φ) (ι:Coord) (w₁:Coord→ℕ) (q:ℕ):Prop where
 diff:ι≠3
 pos₁:0<w₁ ι
 pos₂:0<w₁ 3
 leads:∃c d,Lead (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) q c d
theorem make_cut(hi:ι≠3)(ha:0<w₁ ι)(hb:0<w₁ 3)(hp:WeightCap w₁ q H)
  (he:φ H=0)(hn:φ (pderiv 3 H)≠0):Cut φ ι w₁ q:=
 ⟨hi,ha,hb,exists_lead hi hb hp he hn⟩
theorem Lead.rows(h:Lead K x y a b q c d)(ha:0<a)(hb:0<b)
  {z z':Φ}(hz:(z,z')∈trace K x y a b r):z∈Plane.rows K x y a b c d r:=by
 have hs:trace K x y a b r≤(Plane.rows K x y a b c d r).comap (LinearMap.fst K Φ Φ):=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ij,rfl⟩
  exact h.row ha hb ij.property
 exact hs hz
theorem strip_bound(ha:0<a)(hb:0<b)(hq:c*a+d*b≤q)(r:ℕ):
  (c*(r/b+1)+(r/a+1)*d)*(a*b)≤q*(r+a*b):=by
 have h₁:r/b*b+b≤r+a*b:=Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_mul_of_pos_left _ ha)
 have h₂:r/a*a+a≤r+a*b:=Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_mul_of_pos_right _ hb)
 calc
  _=c*a*(r/b*b+b)+d*b*(r/a*a+a):=by ring
  _≤c*a*(r+a*b)+d*b*(r+a*b):=
   Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
  _≤_:=by rw[←add_mul];exact Nat.mul_le_mul_right _ hq
theorem Cut.capacity{J:Type} [Fintype J]{u:J→Φ}
  (hc:Cut φ ι w₁ q)(hl:LinearIndependent (base φ ι) u)
  (hu:∀j,u j∈sheet φ w₁ w₂ r s):
  Fintype.card J*(w₁ ι*w₁ 3)≤q*(r+w₁ ι*w₁ 3):=by
 obtain⟨c,d,h⟩:=hc.leads
 have hs:Submodule.span (base φ ι) (Set.range u) ≤
   rows (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) c d r:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain⟨P,hP,_,he⟩:=hu j
  rw[←he]
  exact h.rows hc.pos₁ hc.pos₂ (into_trace φ hc.diff hP)
 have ht:=(Submodule.finrank_mono hs).trans (count ..)
 rw[finrank_span_eq_card hl] at ht
 exact(Nat.mul_le_mul_right _ ht).trans (strip_bound hc.pos₁ hc.pos₂ h.fits r)
end Aster71.Plane
end
end
/- AsterPlaneRibbon71 -/
section
/-! Bound independent products by passing to large powers with one shared denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
def Ribbon(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁:Coord→ℕ)(z:Φ)(m t:ℕ):=
 ∃c,∀n:ℕ,∃d:Φ,d≠0∧ ∀i≤n*m,d*z^i∈sheet φ w₁ w₁ (n*t+c) (n*t+c)
theorem ribbon_axis(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁:Coord→ℕ)(ι:Coord):
  Ribbon φ w₁ (axis φ ι) 1 (w₁ ι):=by
 refine⟨0,fun n=>⟨1,one_ne_zero,fun i hi=> ?_⟩⟩
 rw[Nat.mul_one] at hi
 rw[one_mul,add_zero]
 have hc:WeightCap w₁ (n*w₁ ι) (MvPolynomial.X ι^i:MvPolynomial Coord E):=
  ((WeightCap.var ι).pow i).mono (Nat.mul_le_mul_right _ hi)
 exact⟨_,hc,hc,map_pow ..⟩
theorem natural_coeff(hc:∀n:ℕ,n*a≤n*b+c):a≤b:=by
 by_contra! he
 have hh:=Nat.mul_le_mul_left (c+1) (show b+1≤a from he)
 rw[Nat.mul_succ] at hh
 have hh':=hh.trans (hc (c+1))
 omega
theorem independent_times{J:Type}{u:J→Φ}(hu:LinearIndependent K u)(hx:x≠0):
  LinearIndependent K (fun j=>x*u j):=
 hu.map' (LinearMap.mul K Φ x) (LinearMap.ker_eq_bot.mpr
  (fun _ _ he=>mul_left_cancel₀ hx he))
theorem Cut.width_bound (hc : Cut φ ι w₁ q) (hφ : Fractions φ.toRingHom)
    (hz : Ribbon φ w₁ z m t) {u : Fin l → Φ}
    (hi : ∀ r,LinearIndependent (base φ ι) (fun p : Fin l × Fin r => u p.1*z^p.2.val)) :
    l*m*(w₁ ι*w₁ 3) ≤ q*t := by
  obtain ⟨c,hs⟩ := hz
  obtain ⟨a,y,hy,_,hu⟩ := clears (w₁:=w₁) (w₂:=w₁) hφ
    (S:=Submodule.span E (Set.range u)) (Submodule.fg_span (Set.finite_range _))
  apply natural_coeff (c:=q*(a+c+w₁ ι*w₁ 3))
  intro n
  obtain ⟨d,hd,hv⟩ := hs n
  have he := hc.capacity (w₂:=w₁) (r:=a+(n*t+c)) (s:=a+(n*t+c))
    (independent_times (hi (n*m)) (mul_ne_zero hy hd)) (fun p => by
      change y*d*(u p.1*z^p.2.val)∈_
      rw [mul_mul_mul_comm]
      exact combine (hu _ (Submodule.subset_span (Set.mem_range_self p.1))) (hv _ p.2.isLt.le))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  convert he using 1 <;> ring
end Aster71.Plane
end
end
/- AsterPlaneSpread71 -/
section
/-! A coefficient of a monic factor supplies a ribbon whose length is the factor multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
theorem factor_member(E:Type)[Field E][Algebra E Φ](hh:h≠0)(hf:f∈parts h)
  (i n j:ℕ)(hj:j≤n*copies h f):
  h.leadingCoeff^n*f.coeff i^j∈spread E h^n:=by
 unfold Pool.spread
 rw[mul_pow,←prod_pow]
 refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _) ?_
 rw[←Finset.prod_erase_mul _ _ hf]
 have he:(1:Φ)∈ ∏g∈(parts h).erase f,(cloud E g^copies h g)^n:=by
  refine product_one fun g hg=> ?_
  have hm:=monic_cloud E (good hh (mem_of_mem_erase hg)).2.1
  simpa using Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hm (copies h g)) n
 have ht:f.coeff i^j∈ (cloud E f^copies h f)^n:=by
  rw[←pow_mul,mul_comm (copies h f)]
  exact one_up (monic_cloud E (good hh hf).2.1) hj
   (Submodule.pow_mem_pow _ (cloud_coeff E f i) j)
 simpa only[one_mul] using Submodule.mul_mem_mul he ht
theorem ribbon_factor(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:cloud E h≤sheet φ w₁ w₁ t t)(i:ℕ):
  Ribbon φ w₁ (f.coeff i) (copies h f) t:=by
 obtain⟨y,c,hy,hs⟩:=asymptotic_spread hφ hh hp
 refine⟨c,fun n=>⟨y*h.leadingCoeff^n,mul_ne_zero hy
  (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh)),fun j hj=> ?_⟩⟩
 rw[mul_assoc]
 exact hs n _ (factor_member E hh hf i n j hj)
theorem ribbon_total(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:h∈Banner.roof φ l a b n)(i:ℕ):
  Ribbon φ (fun _=>1) (f.coeff i) (copies h f) a:=by
 apply ribbon_factor hφ hh hf _ i
 refine cloud_le.mpr fun j=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 j
 have hv:WeightCap (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
 exact⟨P,hv,hv,he⟩
end Aster71.Plane
end
end
/- AsterPlaneTensor71 -/
section
/-! Independent powers over a field remain independent blocks over a smaller field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
theorem trans_powers(hx:Transcendental K x)(r:ℕ):
  LinearIndependent K (fun i:Fin r=>x^i.val):=by
 rw[Fintype.linearIndependent_iff]
 intro f hf i
 have he: ∑j:Fin r,Polynomial.C (f j)*Polynomial.X^j.val=0:=by
  apply transcendental_iff_injective.mp hx
  simpa only[map_sum,map_mul,map_pow,map_zero,Polynomial.aeval_C,Polynomial.aeval_X]
   using (show(Polynomial.aeval x) (∑j:Fin r,Polynomial.C (f j)*Polynomial.X^j.val)=
    (Polynomial.aeval x) (0:Polynomial K) by
     simpa only[map_sum,map_mul,map_pow,map_zero,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.smul_def] using hf)
 have ht:=congrArg (fun p:Polynomial K=>p.coeff i.val) he
 simpa[Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using ht
theorem tensor{I J:Type} [Fintype I][Fintype J]{u:I→Φ}{v:J→Φ}
  {L:IntermediateField K Φ}(hu:LinearIndependent L u)(hv:LinearIndependent K v)
  (hm:∀j,v j∈L):
  LinearIndependent K (fun ij:I×J=>u ij.1*v ij.2):=by
 rw[Fintype.linearIndependent_iff] at hu hv ⊢
 intro f hf ij
 have h (i:I):(∑j:J,f (i,j)•v j)∈L:=
  L.sum_mem (fun j _=>by
   rw[Algebra.smul_def]
   exact L.mul_mem (L.algebraMap_mem _) (hm j))
 let d (i:I):L:=⟨_,h i⟩
 have hd: ∑i,d i•u i=0:=by
  rw[Fintype.sum_prod_type] at hf
  refine Eq.trans (sum_congr rfl (fun i _=> ?_)) hf
  change (∑j:J,f (i,j)•v j)*u i=_
  rw[sum_mul]
  exact sum_congr rfl (fun j _=>by rw[smul_mul_assoc,mul_comm])
 have he: ∑j:J,f (ij.1,j)•v j=0:=congrArg Subtype.val (hu d hd ij.1)
 exact hv _ he ij.2
theorem tensor_reverse{I J:Type} [Fintype I][Fintype J]{u:I→Φ}{v:J→Φ}
  {L:IntermediateField K Φ}(hu:LinearIndependent L u)(hv:LinearIndependent K v)
  (hm:∀j,v j∈L):
  LinearIndependent K (fun ij:J×I=>v ij.1*u ij.2):=by
 simpa only[Function.comp_def,Prod.fst_swap,Prod.snd_swap,mul_comm]
  using (tensor hu hv hm).comp Prod.swap (Equiv.prodComm J I).injective
end Aster71.Plane
end
end
/- AsterPlaneDerive71 -/
section
/-! A derivative killing the base separates the first characteristic-many powers of a moving element. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
def Quiet(K:Type)[Field K][Algebra K Φ](δ:Derivation ℤ Φ Φ):=
 ∀k,δ (algebraMap K Φ k)=0
theorem Quiet.adjoin(hd:Quiet K δ){s:Set Φ}(hs:∀y∈s,δ y=0):
  Quiet (IntermediateField.adjoin K s) δ:=by
 intro z
 change δ z.val=0
 refine IntermediateField.adjoin_induction (F:=K) (motive:=fun v _=>δ v=0)
  hs hd ?_ ?_ ?_ z.property
 · intro x y _ _ hx hy
   rw[map_add,hx,hy,add_zero]
 · intro x _ hx
   rw[Derivation.leibniz_inv,hx]
   simp
 intro x y _ _ hx hy
 rw[δ.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
theorem Quiet.step(hd:Quiet K δ)(c:K)(i:ℕ)(x:Φ):
  δ (c•(x^(i+1)))=δ x*((c*(↑(i+1:ℕ):K))•x^i):=by
 rw[Algebra.smul_def,Algebra.smul_def,δ.leibniz,δ.leibniz_pow,hd,map_mul,map_natCast,
  smul_zero,add_zero,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel]
 ring
theorem Quiet.powers[CharP Φ p](hd:Quiet K δ)(hx:δ x≠0)
  (hn:n≤p):LinearIndependent K (fun i:Fin n=>x^i.val):=by
 induction n with
 | zero=>rw[Fintype.linearIndependent_iff];intro _ _ i;exact Fin.elim0 i
 | succ n ih=>
  rw[Fintype.linearIndependent_iff]
  intro f hf
  let g (i:Fin n):K:=f i.succ*(↑(i.val+1:ℕ):K)
  rw[Fin.sum_univ_succ,Fin.val_zero,pow_zero] at hf
  have he: ∑i:Fin n,g i•x^i.val=0:=by
   apply mul_left_cancel₀ hx
   rw[mul_zero,Finset.mul_sum]
   have h:=congrArg δ hf
   rw[map_add,map_sum,map_zero,Algebra.smul_def,mul_one,hd,zero_add] at h
   exact Eq.trans (sum_congr rfl fun i _=>(hd.step (f i.succ) i.val x).symm) h
  have hg:=Fintype.linearIndependent_iff.mp (ih (by omega)) g he
  have hs (i:Fin n):f i.succ=0:=by
   have h₀:(↑(i.val+1:ℕ):K)≠0:=by
    intro h
    have h':=congrArg (algebraMap K Φ) h
    rw[map_natCast,map_zero] at h'
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
     ((CharP.cast_eq_zero_iff Φ p _).mp h')
   exact(mul_eq_zero.mp (hg i)).resolve_right h₀
  exact Fin.cases (by simpa[hs,Algebra.smul_def] using hf) hs
end Aster71.Plane
end
end
/- AsterPlaneVariation71 -/
section
/-! Derivatives detect variations larger than the permitted filtered dimension in characteristic p. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
theorem trans_block{u:Fin l→Φ}(hx:Transcendental K x)
  (hu:LinearIndependent (IntermediateField.adjoin K {x}) u)(r:ℕ):
  LinearIndependent K (fun p:Fin l×Fin r=>u p.1*x^p.2.val):=
 tensor hu (trans_powers hx r)
  (fun i=>pow_mem (IntermediateField.mem_adjoin_simple_self K x) i.val)
theorem algebraic_block[CharP Φ p](hx:Transcendental K x)
  (hz:IsAlgebraic K z)(hd:Quiet K δ)(hv:δ z≠0)
  (hl:l≤p)(r:ℕ):
  LinearIndependent K (fun p:Fin l×Fin r=>z^p.1.val*x^p.2.val):=by
 have:Algebra.IsAlgebraic K (IntermediateField.adjoin K {z}):=
  IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
 exact tensor_reverse (trans_powers (hx.extendScalars (IntermediateField.adjoin K {z})) r)
  (hd.powers hv hl) (fun i=>pow_mem (IntermediateField.mem_adjoin_simple_self K z) i.val)
theorem Cut.fixed[CharP Φ p](hc:Cut φ ι w₁ q)(hφ:Fractions φ.toRingHom)
  (ht:Transcendental (base φ ι) (axis φ ι))(hq:q<p)
  (hd:Quiet (base φ ι) δ)(hz:IsAlgebraic (base φ ι) z):δ z=0:=by
 by_contra hv
 have hh:=hc.width_bound hφ (ribbon_axis φ w₁ ι) (u:=fun i:Fin p=>z^i.val)
  (algebraic_block ht hz hd hv le_rfl)
 have he:=Nat.mul_lt_mul_of_pos_right hq hc.pos₁
 rw[Nat.mul_one,←Nat.mul_assoc] at hh
 exact he.not_ge ((Nat.le_mul_of_pos_right _ hc.pos₂).trans hh)
theorem Cut.algebraic[CharP Φ p](hc:Cut φ ι w₁ q)
  (hφ:Fractions φ.toRingHom)(hr:Ribbon φ w₁ z m t)(hm:0<m)(hq:q*t<p)
  (hd:Quiet (base φ ι) δ)(hz:δ z=0)(hx:δ x≠0):
  IsAlgebraic (base φ ι) z:=by
 by_contra ht
 have hv:Quiet (IntermediateField.adjoin (base φ ι) {z}) δ:=
  hd.adjoin (by rintro _ rfl;exact hz)
 have hh:=hc.width_bound hφ hr (u:=fun i:Fin p=>x^i.val)
  (trans_block ht (hv.powers hx le_rfl))
 exact hq.not_ge ((Nat.le_mul_of_pos_right _ hm).trans
  ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hc.pos₁ hc.pos₂)).trans hh))
end Aster71.Plane
end
end
/- AsterPlanePartial71 -/
section
/-! A free partial derivative and the normalized jet derivative extend to the section field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
structure Partial(φ:MvPolynomial Coord E →ₐ[E] Φ) (ι:Coord) (δ:Derivation ℤ Φ Φ):Prop where
 quiet:Quiet E δ
 own:δ (axis φ ι)=1
 rest:∀i∈outside ι,δ (axis φ i)=0
theorem Partial.base(hd:Partial φ ι δ):Quiet (Plane.base φ ι) δ:=
 hd.quiet.adjoin (by rintro _ ⟨i,hi,rfl⟩;exact hd.rest i hi)
def transverse(H:MvPolynomial Coord E):
  Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E):=
 pderiv 3 H•(pderiv (R:=E) (σ:=Coord) 2).restrictScalars ℤ-pderiv 2 H•(pderiv (R:=E) (σ:=Coord) 3).restrictScalars ℤ
theorem transverse_apply(H P:MvPolynomial Coord E):
  transverse H P=pderiv 3 H*pderiv 2 P-pderiv 2 H*pderiv 3 P:=rfl
theorem last_partial(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0):∃δ,Partial φ 2 δ:=by
 have ht:Tangent (transverse H) (RingHom.ker φ.toRingHom):=by
  rw[ker_span hp]
  apply Tangent.principal
  rw[transverse_apply,mul_comm,sub_self]
  exact Ideal.zero_mem _
 obtain⟨D,hD⟩:=hφ.extend ht
 let z:=φ (pderiv 3 H)
 have he (P:MvPolynomial Coord E):
   (z⁻¹•D) (φ P)=z⁻¹*φ (transverse H P):=congrArg (z⁻¹ * ·) (hD P)
 refine⟨z⁻¹•D,?_,?_,?_⟩
 · intro c
   rw[←φ.commutes,he,transverse_apply]
   change z⁻¹*φ (pderiv 3 H*pderiv 2 (C c)-pderiv 2 H*pderiv 3 (C c))=0
   simp
 · rw[axis,he,transverse_apply]
   simpa[pderiv_X,z] using inv_mul_cancel₀ hn
 intro i hi
 obtain⟨hi,hj⟩:=hi
 rw[axis,he,transverse_apply]
 simp[pderiv_X,hi,hj]
structure Flow(φ:MvPolynomial Coord E →ₐ[E] Φ) (d₀:Derivation ℤ E E)
  (D₀:Derivation ℤ Φ Φ):Prop where
 start:∀c,D₀ (algebraMap E Φ c)=algebraMap E Φ (d₀ c)
 next:∀i:Coord,∀h:i<3,D₀ (axis φ i)=axis φ ⟨i.val+1,by omega⟩
theorem has_flow(hd:Follows φ H d₀ δ)(hn:φ (pderiv 3 H)≠0):
  ∃D₀,Flow φ d₀ D₀∧ ∀z,δ z=0→D₀ z=0:=by
 let z:=φ (pderiv 3 H)
 have he (P:MvPolynomial Coord E):
   (z⁻¹•δ) (φ P)=z⁻¹*φ (Deck.shift d₀ H P):=congrArg (z⁻¹ * ·) (hd P)
 refine⟨z⁻¹•δ,⟨?_,?_⟩,fun x hx=>by rw[smul_apply,hx,smul_zero]⟩
 · intro c
   rw[←φ.commutes,←φ.commutes,he,Deck.shift,Implicit.delta]
   change z⁻¹*φ (dr d₀ _ _ (C c))=φ (C (d₀ c))
   rw[dr_C,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
 intro i hi
 rw[axis,he,Deck.shift,Implicit.delta,dr_X,Implicit.W,ite_eq_right hi.ne,sub_zero,
  after,dite_eq_left hi,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
 rfl
end Aster71.Plane
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem jump_score(hf:f≠0){x:Φ}(hs:score v 0 f<v.val x):
  score v 0 f+1≤v.val x:=by
 obtain⟨j,_,he,_⟩:=v.first 0 hf
 rw[zero_mul,add_zero] at he
 rw[←he] at hs ⊢
 exact v.jump hs
theorem discrete_shift(hz:Holds v z 0)(hμ:0<μ)(hf:f≠0)
  (he:0≤η)(ht:η*lift v μ z f≤1):
  Prices v η (taylor z f) f.natDegree (score v 0 f) (lift v μ z f):=by
 have hp:=price_shift hz hμ hf
 refine⟨hp.low,hp.high,hp.plain,fun i hi=> ?_⟩
 rcases le_or_gt (lift v μ z f) (i:ℚ) with h|h
 · linarith only[hp.plain i hi,mul_le_mul_of_nonneg_left h he]
 have hj:=jump_score hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[hp.tilt i hi,mul_lt_mul_of_pos_left h hμ])
 linarith only[hj,ht,mul_nonneg he (Nat.cast_nonneg (α:=ℚ) i)]
theorem moving_gain_capped(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (ha:0<lift v μ z f)(he:coeffDer δ f≠0):
  Holds v (moving δ h l a) (((min a (copies h f):ℕ):ℚ)*copies h f):=by
 have step (g) (hg:g∈parts h):
   Holds v (trial δ h g l^quota δ h a g)
    (l*(copies h g*score v 0 g)+(if g=f then ((min a (copies h f):ℕ):ℚ)*copies h f else 0)):=by
  by_cases hgf:g=f
  · subst g
    rw[quota,ite_eq_left he,ite_eq_left rfl]
    refine((strong_trial hv hz hc hμ hu hh hf hl ha).pow (min a (copies h f))).mono ?_
    have h₁:((min a (copies h f):ℕ):ℚ)≤copies h f:=Nat.cast_le.mpr (min_le_right ..)
    have h₃:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
     (monic_nonpos v (good hh hf).2.1)
    have h₄:=mul_le_mul_of_nonpos_right h₁ h₃
    linarith only[h₄]
  rw[ite_eq_right hgf,add_zero]
  refine((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
  have h₁:(quota δ h a g:ℚ)≤copies h g:=by exact_mod_cast (quota_le δ h a g).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (monic_nonpos v (good hh hg).2.1)
  rw[mul_left_comm (l:ℚ)]
  exact mul_le_mul_of_nonpos_right h₁ h₂
 have hs:=Holds.prod step
 rw[sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
 refine(((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[score_sum _ hh] at h₁
 linarith only[h₁]
/-- The integral valuation upgrades any positive lift to a matching order of
the derivation resultant.  Below the unit threshold we rescale the tilt. -/
theorem paired_lift(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hf:f≠0)(ha:0<lift v μ z f):
  Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
   (2*f.natDegree*score v 0 f+lift v μ z f):=by
 rw[←resultant_shift f (show(coeffDer δ f).natDegree≤f.natDegree from turn_degree δ 1 _) z,
  shift_fixed hc]
 have aux {r:ℚ} (hp:Prices v r (taylor z f) f.natDegree (score v 0 f) (lift v μ z f))
   (hr:0≤r)(h:1≤r*lift v μ z f):
   Holds v (resultant (taylor z f) (coeffDer δ (taylor z f)) f.natDegree f.natDegree)
    (2*f.natDegree*score v 0 f+lift v μ z f):=by
  refine(resultant_price hp (hp.steady hv) hr).mono ?_
  linarith only[mul_le_mul_of_nonneg_right h ha.le]
 rcases le_total 1 (μ*lift v μ z f) with he|_
 · exact aux (price_shift hz hμ hf) hμ.le he
 have hi:=inv_mul_cancel₀ ha.ne'
 exact aux (discrete_shift hz hμ hf (inv_nonneg.mpr ha.le) hi.le) (inv_nonneg.mpr ha.le) hi.ge
theorem trial_lift(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l):
  Holds v (trial δ h f l) (l*score v 0 f+copies h f*lift v μ z f):=by
 rcases (lift_nonneg hz hμ (good hh hf).1.ne_zero).eq_or_lt with he|ha
 · rw[←he,mul_zero,add_zero]
   exact basic_trial hv hu f l
 have h₁:=paired_lift hv hz hc hμ (good hh hf).1.ne_zero ha
 rw[trial_identity hh hf hl]
 refine((((Holds.nat v _).pow _).mul (h₁.pow _)).mul (simple_price _ _ _)).mono ?_
 obtain⟨hd,hs⟩:=rest_formula v hh hf
 rw[hd,hs]
 have h₂:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
 have h₃:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (monic_nonpos v (good hh hf).2.1)
 linarith only[h₂,h₃]
theorem trial_sum(hv:Steady v δ)(hz:Holds v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hl:h.natDegree≤l)(a:ℕ):
  Holds v (moving δ h l a)
   (∑f∈parts h,(quota δ h a f:ℚ)*(copies h f*lift v μ z f)):=by
 have step (f) (hf:f∈parts h):
   Holds v (trial δ h f l^quota δ h a f)
    (l*(copies h f*score v 0 f)+(quota δ h a f:ℚ)*(copies h f*lift v μ z f)):=by
  refine((trial_lift hv hz hc hμ hu hh hf hl).pow (quota δ h a f)).mono ?_
  have h₁:(quota δ h a f:ℚ)≤copies h f:=by exact_mod_cast (quota_le δ h a f).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (monic_nonpos v (good hh hf).2.1)
  linarith only[mul_le_mul_of_nonpos_right h₁ h₂]
 have hs:=Holds.prod step
 rw[sum_add_distrib,←mul_sum] at hs
 refine(((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[score_sum _ hh] at h₁
 linarith only[h₁]
theorem collision_diagonal(hz:Holds v z 0)(hμ:0<μ)(hh:h≠0)(hl:h.natDegree≤l):
  Holds v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-
   ∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f))):=by
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  exact(pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
 rw[total_price _ _ _ hh] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 push_cast
 linarith only[h₂]
theorem charge_joint(hμ:0<μ)(ha:0≤α)(ht:α<τ)
  (hy:τ*β≤τ*α*γ+(τ-α)*η)
  (hx:2*κ*ω+μ*(γ^2-β)≤q₀)
  (hs:μ*τ*(τ-α)≤2*κ*ω+μ*(γ^2-α*γ)):
  1≤q₀/(μ*τ*(τ-α))+η/(τ*τ):=by
 have ht':=ha.trans_lt ht
 have hp:=sub_pos.mpr ht
 have hc:τ*μ*τ*(τ-α)≤τ*q₀+μ*(τ-α)*η:=by
  linarith only[mul_le_mul_of_nonneg_left hy hμ.le,
   mul_le_mul_of_nonneg_left hx ht'.le,mul_le_mul_of_nonneg_left hs ht'.le]
 field_simp
<;>linarith only[hc]
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Local.combined(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:Guarded E δ h a)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ⌉₊ ≠ 0 →
   (a:ℚ)<τ→1≤x/(μ*τ*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
 have h₂:=mul_pos ht ht
 by_cases hy':τ*τ≤y
 · exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr hy')
 have h₃:=hv.sloped hz hh hu hs
 let A:= ⌈τ⌉₊
 have hA:τ≤(A:ℚ):=Nat.le_ceil _
 have hy₀:=(trial_sum hd hz hc hμ hu hh hl A hn₂).trans hyx
 have hx₀:=(collision_diagonal hz hμ hh hl hn₁).trans hxy
 have hsup:=supporting hu hμ.le (Nat.cast_nonneg _) ha hl' (β:=lift v μ z h)
  (by rw[gain_eq hμ,gain,add_sub_cancel];exact h₃)
 apply charge_joint hμ (Nat.cast_nonneg _) hlt _ hx₀ hsup
 refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₀ (sub_nonneg.mpr hlt.le)))
 rw[lift_sum _ _ _ hh,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun f hf=> ?_
 have hg:=lift_nonneg hz hμ (good hh hf).1.ne_zero
 rcases hg.eq_or_lt with hz₀|hp
 · simp[←hz₀]
 have hpos:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) (copies h f)) hp.le
 rcases le_or_gt (copies h f) a with hba|hb
 · have hb':=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba:(copies h f:ℚ)≤a) ht.le
   have hq:=mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg
    (Nat.cast_nonneg (α:=ℚ) (quota δ h A f)) hpos)
   linarith only[mul_le_mul_of_nonneg_right hb' hpos,hq]
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hp.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
 have hb':(copies h f:ℚ)≤τ:=by
  by_contra! hbig
  have hm':=(moving_gain_capped (a:=A) hd hz hc hμ hu hh hf hl hp hd' hn₂).trans hyx
  rw[Nat.cast_min] at hm'
  exact hy' ((mul_le_mul (le_min hA hbig.le) hbig.le ht.le
   (ht.le.trans (le_min hA hbig.le))).trans hm')
 rw[quota,ite_eq_left hd',Nat.cast_min,min_eq_right (hb'.trans hA)]
 have hq:=mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℚ) a)
 linarith only[mul_le_mul_of_nonneg_right hq hpos]
end Aster71.Gauge
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
theorem Setting.totalOrder(hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hp:Asymptotic φ B₀.S B₀.T a b S)(hm:x∈S)(hx:x≠0)
  (hs:I₁⊆I₀):
  (∑z∈I₁,(v₀ z).val x)≤A₀/720*charge B₀ l₀ b₀ u₀ a b:=by
 obtain⟨y,c,hy,hp⟩:=hp
 refine coefficient_le (c:=∑z∈I₁,(v₀ z).val y) (d:=A₀/720*charge B₀ l₀ b₀ u₀ c c) ?_
 intro n
 have hn:=mul_ne_zero hy (pow_ne_zero n hx)
 have hu:=hb.order_bound (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hs
 rw[charge_add,charge_mul] at hu
 have hv':(∑z∈I₁,((v₀ z).val y+n*(v₀ z).val x))≤ ∑z∈I₁,(v₀ z).val (y*x^n):=
  Finset.sum_le_sum fun z hz=>((Holds.self _ _).mul ((Holds.self (v₀ z) x).pow n)) hn
 rw[sum_add_distrib,←mul_sum] at hv'
 linarith only[hu,hv']
theorem Setting.sumPlus(hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hp:Asymptotic φ B₀.S B₀.T a b S)(hm:x∈S)(hx:x≠0)
  (hs:I₁⊆I₀):
  (∑z∈I₁,max 0 ((v₀ z).val x))≤A₀/720*charge B₀ l₀ b₀ u₀ a b:=by
 have ht:=hb.totalOrder hp hm hx
  ((filter_subset (fun z=>0≤(v₀ z).val x) I₁).trans hs)
 rw[sum_filter] at ht
 simpa only[max_def] using ht
def shared(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)
variable{d₀:Derivation ℤ E E}
theorem Setting.combined[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hguard:Guarded E δ h k)
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let I:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=filter_subset ..
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
 have hg:=hd.growth hb.scene.standard hb.model.law hs ht hcap
 have he:=collision_ne hh (hlen.trans_lt hl) l
 have he':=moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
  (collision_space E hh hlen) he hsI
 have hy:=hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
  (moving_space E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[charge_add,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=moving δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*τ*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ,hne⟩:=mem_filter.mp hI
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.combined (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   hguard hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 rw[←hsplit,Nat.cast_add,shared,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end Aster71.Deck
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section Facet
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {f g h:Polynomial Φ} {a b c j k l m n:ℕ} {z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ α β τ:ℚ}
-- A fixed row break at one keeps the two lowest terms of the diagonal resultant.
theorem rampResult (hf:Prices v μ f m q₀ α) (hg:Prices v μ g n q₁ β)
  (hμ:0≤μ) (c:ℕ)
  (hc:τ≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n):
  Holds v (resultant f g m n) (n*q₀+m*q₁+μ*τ):=by
 let R:=fun i:Fin (m+n)=>μ*ramp (c+β) i
 let D:Fin (m+n)→ℚ:=fun j:Fin (m+n)=>j.addCases
  (fun u:Fin m=>q₁-μ*ramp c u) (fun u:Fin n=>q₀-μ*ramp (β-(α-c)) u)
 have h (i j:Fin (m+n)):Holds v (sylvester f g m n i j) (R i+D j):=by
  unfold sylvester R D
  rw[Matrix.of_apply]
  induction j using Fin.addCases with
  | left j=>
   rw[Fin.addCases_left,Fin.addCases_left]
   split
   next hj=>rw[add_comm (c:ℚ) β];exact hg.column hμ c hj.1
   exact Holds.zero _ _
  | right j=>
   rw[Fin.addCases_right,Fin.addCases_right]
   split
   next hj=>
    rw[show(c:ℚ)+β=α+(β-(α-c)) by ring]
    exact hf.column hμ _ hj.1
   exact Holds.zero _ _
 refine(det_rows _ R D h).mono ?_
 unfold R D
 rw[row_total,Fin.sum_univ_add]
 simp only[Fin.addCases_left,Fin.addCases_right,col_total]
 linarith only[mul_le_mul_of_nonneg_left hc hμ]
theorem pulse_extra (hz:Holds v z 0) (hμ:0<μ) (hf:f≠0)
  (hL:1≤lift v μ z f):
  Holds v (pulse f f)
   (f.natDegree*score v 0 f+f.natDegree*score v 0 f+μ*(2*(lift v μ z f-1))):=by
 have h₁:=price_shift hz hμ hf
 have h₂:=h₁.derivative_form hμ
 rw[max_eq_right (sub_nonneg.mpr hL)] at h₂
 rw[pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
 refine rampResult h₁ h₂ hμ.le 1 ?_
 have hn:1≤f.natDegree:=by exact_mod_cast hL.trans h₁.high
 have hc:=stairs_mono (lift v μ z f) (Nat.add_le_add hn hn)
 have he:stairs 0 f.natDegree=0:=by
  simpa[stairs] using (stairs_end (m:=0) (Nat.zero_le f.natDegree)).symm
 have hOne:stairs 1 f.natDegree=1:=by
  have h:=(stairs_end hn).symm
  norm_num[stairs,sum_range_succ,ramp] at h
  exact h
 norm_num only[hOne,Nat.cast_one,sub_self,he,show(1:ℚ)+(lift v μ z f-1)=lift v μ z f by ring]
 norm_num[stairs,sum_range_succ,ramp,max_eq_right h₁.low,
  max_eq_right (sub_nonneg.mpr hL)] at hc ⊢
 linarith only[hc]
theorem pulse_plain (hz:Holds v z 0) (hμ:0<μ) (hf:f≠0):
  Holds v (pulse f f) (f.natDegree*score v 0 f+f.natDegree*score v 0 f):=by
 have h₁:=price_shift hz hμ hf
 rw[pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
 refine(resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
 exact le_add_of_nonneg_right (mul_nonneg hμ.le (mul_nonneg h₁.low (le_max_left ..)))
-- The upper bound on what the diagonal can subtract is superadditive.
def taxCap (q x:ℚ):=min (x^2) (q^2+(x-q)^2)
theorem tax_add {q x y:ℚ} (_hq:0≤q) (hx:0≤x) (hy:0≤y):
  taxCap q x+taxCap q y≤taxCap q (x+y):=by
 unfold taxCap
 apply le_min
 · exact(add_le_add (min_le_left ..) (min_le_left ..)).trans
    (by nlinarith only[mul_nonneg hx hy])
 rcases le_total q x with h|h
 · exact(add_le_add (min_le_right ..) (min_le_left ..)).trans
    (by nlinarith only[mul_nonneg (sub_nonneg.mpr h) hy])
 rcases le_total q y with h'|h'
 · exact(add_le_add (min_le_left ..) (min_le_right ..)).trans
    (by nlinarith only[mul_nonneg hx (sub_nonneg.mpr h')])
 exact(add_le_add (min_le_left ..) (min_le_left ..)).trans
  (by nlinarith only[mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])
theorem tax_sum {ι:Type} (I:Finset ι) (w:ι→ℚ) (q:ℚ) (hq:0≤q)
  (hw:∀i∈I,0≤w i):
  ∑i∈I,taxCap q (w i)≤taxCap q (∑i∈I,w i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp[taxCap,sq_nonneg]
 | @insert i I hi ih=>
  have ht:∀j∈I,0≤w j:=fun j hj=>hw _ (mem_insert_of_mem hj)
  rw[sum_insert hi,sum_insert hi]
  exact(add_le_add le_rfl (ih ht)).trans
   (tax_add hq (hw _ (mem_insert_self ..)) (sum_nonneg ht))
end Aster71.Gauge
end
end Facet
section FacetPrice
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {f g h:Polynomial Φ} {a b c j k l m n:ℕ} {z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ α β τ:ℚ}
-- Keep the ordinary product of pairwise resultants, but strengthen its diagonal.
theorem diagonalLift (hz:Holds v z 0) (hμ:0<μ) (hf:f≠0)
  (hc:0<lift v μ z f→m≤a):
  Holds v (pulse f f^(m*m))
   (((m*m:ℕ):ℚ)*price v μ z f f+μ*((m:ℚ)*(m*lift v μ z f)-taxCap a (m*lift v μ z f))):=by
 let x:=(m:ℚ)*lift v μ z f
 have ha:(0:ℚ)≤a:=Nat.cast_nonneg _
 have hl:=lift_nonneg hz hμ hf
 have hn:=Nat.cast_nonneg (α:=ℚ) m
 rcases le_total x (a:ℚ) with h|h
 · have hc':taxCap a x=x^2:=min_eq_left (by nlinarith only[mul_nonneg ha (sub_nonneg.mpr h)])
   refine((pulse_plain hz hμ hf).pow (m*m)).mono ?_
   rw[show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
   unfold x
   push_cast
   exact le_of_eq (by ring)
 rcases hl.eq_or_lt with h₀|h₀
 · refine((pulse_price hz hμ hf hf).pow (m*m)).mono ?_
   rw[←h₀,mul_zero,mul_zero,taxCap]
   simp
 have hm:(m:ℚ)≤a:=by exact_mod_cast hc h₀
 have hc':taxCap a x=(a:ℚ)^2+(x-a)^2:=
  min_eq_right (by nlinarith only[mul_nonneg ha (sub_nonneg.mpr h)])
 rcases le_total ((a:ℚ)+m) x with hx|hx
 · refine((pulse_price hz hμ hf hf).pow (m*m)).mono (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr ?_)))
   rw[show taxCap a (m*lift v μ z f)=_ from hc']
   change (m:ℚ)*x≤_
   nlinarith only[mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
    mul_nonneg ha (sub_nonneg.mpr hm)]
 by_cases he:m=0
 · subst m
   refine((pulse_price hz hμ hf hf).pow (0*0)).mono ?_
   simp[taxCap]
 have hL:1≤lift v μ z f:=by
  apply le_of_mul_le_mul_left _ (show(0:ℚ)<m by positivity)
  rw[mul_one]
  exact hm.trans h
 refine((pulse_extra hz hμ hf hL).pow (m*m)).mono ?_
 rw[show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
 have hd:=mul_nonneg hμ.le (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx))
 unfold x at hd ⊢
 push_cast
 linarith only[hd]
theorem compressed (ht:free v μ z h a) (hz:Holds v z 0) (hμ:0<μ) (hh:h≠0)
  (hl:h.natDegree≤l):
  Holds v (collision h l)
   (2*l*score v 0 h+μ*(2*a*(lift v μ z h-a))):=by
 let wgt:=fun f=>(copies h f:ℚ)*lift v μ z f
 let adjFee:=fun f=>μ*(copies h f*wgt f-taxCap a (wgt f))
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
    (if g=f then adjFee f else 0))):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    exact diagonalLift hz hμ (good hh hf).1.ne_zero (ht f hf)
  rw[ite_eq_right he,add_zero]
  exact(pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
 have hdiag (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then adjFee f else 0)=adjFee f:=by rw[sum_ite_eq',ite_eq_left hf]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hdiag,total_price _ _ _ hh] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hx:(∑f∈parts h,wgt f)=lift v μ z h:=(lift_sum v μ z hh).symm
 have hd:=tax_sum (parts h) wgt a (Nat.cast_nonneg _)
  (fun f hf=>mul_nonneg (Nat.cast_nonneg _) (lift_nonneg hz hμ (good hh hf).1.ne_zero))
 rw[hx] at hd
 have h₁:=mul_le_mul_of_nonneg_left (hd.trans (min_le_right ..)) hμ.le
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 unfold adjFee wgt
 unfold wgt at h₁
 rw[←mul_sum,sum_sub_distrib]
 push_cast
 linarith only[h₁,h₂]
theorem strongRetained (ht:free v μ z h a) (hz:Holds v z 0) (hμ:0<μ) (hh:h≠0)
  (hl:h.natDegree≤l) (hu:0≤score v 0 h) (ha:(a:ℚ)≤τ) (hl':τ≤l)
  (hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*(2*a)*(τ-a)):=by
 refine(compressed ht hz hμ hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[gain_eq hμ,gain,add_sub_cancel];exact hs
 have h₁:=mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) a)
 have h₂:=mul_le_mul_of_nonneg_right (ha.trans hl') hu
 linarith only[h₁,h₂]
end Aster71.Gauge
end
end FacetPrice
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DiscretePulse
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
private theorem pulse_shift_discrete(f g:Polynomial Φ)(z:Φ):
  pulse f g=resultant (taylor z f) (taylor z (if f=g then derivative g else g))
   f.natDegree g.natDegree:=
 (resultant_shift f (partner_degree f g) z).symm
theorem lift_second(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/46)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (taylor_ne z hf)
 have he':=gain_eq hμ v z f
 rw[gain,←he] at he'
 have hv:=(price_shift hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=jump_score hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
def smallPart(x:ℚ):ℚ:=if x≤1 then x else 0
theorem small_limits(hx:0≤α):
  0≤ smallPart α∧smallPart α≤α∧smallPart α≤1:=by
 unfold smallPart
 split<;>exact⟨by linarith,by linarith,by linarith⟩
theorem discrete_diag(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/46)
  (hf:f≠0):
  Holds v (pulse f f)
   (price v μ z f f+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z f)) +
    μ*(lift v μ z f-2*(smallPart (lift v μ z f))^2 -
     (lift v μ z f-smallPart (lift v μ z f))^2/40)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(pulse_plain hz hμ hf).mono ?_
   rw[smallPart,ite_eq_left h,price,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[smallPart,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 40 with ht|ht
 · have hl:=lift_second hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=discrete_shift hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.derivative_form (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[pulse_shift_discrete f f z,ite_eq_left rfl,taylor_derivative]
   refine(resultant_price hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[price,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl]
 refine(pulse_price hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem discrete_pair(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/46)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  Holds v (pulse f g)
   (price v μ z f g+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=discrete_shift hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=discrete_shift hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[pulse_shift_discrete f g z,ite_eq_right (Ne.symm hne)]
     refine(resultant_price hp hq zero_le_one).mono ?_
     rw[price,ite_eq_right hne,smallPart,ite_eq_left hx,smallPart,ite_eq_left hy]
     have hn:=mul_nonneg (lift_nonneg hz hμ hf) (lift_nonneg hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[smallPart,ite_eq_right hy,mul_zero,add_zero] using pulse_price hz hμ hf hg
 simpa only[smallPart,ite_eq_right hx,zero_mul,mul_zero,add_zero] using pulse_price hz hμ hf hg
end Aster71.Gauge
end
end DiscretePulse
section DiscreteLoss
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
theorem small_loss{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/39:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/40):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/40 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/39
 nlinarith only[hs,sq_nonneg (40*(U-q)+V)]
theorem discrete_base(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/46)(hh:h≠0)(hl:h.natDegree≤l):
  Holds v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/39)):=by
 let liftSum:=fun f=>(copies h f:ℚ)*lift v μ z f
 let S:=fun f=>(copies h f:ℚ)*smallPart (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/40
 let D:=fun f=>(copies h f:ℚ)*liftSum f-T f
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((discrete_diag hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((discrete_pair hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,total_price _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(copies h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/39:=by
  rw[lift_sum v μ z hh]
  apply small_loss (parts h) liftSum S a
  intro f hf
  have hx:=lift_nonneg hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=small_limits hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,smallPart,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(copies h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (copies h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def discreteWidth(τ k:ℚ):=(38*τ+40*k)/39
theorem discreteRetained(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/46)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*discreteWidth τ a*(τ-a)):=by
 refine(discrete_base ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[gain_eq hμ,gain,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤76*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 76*τ+2*a≤78*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold discreteWidth
 linarith only[h₁,h₂,h₃]
end Aster71.Gauge
end
end DiscreteLoss
section FacetToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def shiftWidth(μ τ k:ℚ):=
 if μ≤1/46 then discreteWidth τ k else 2*k
theorem shiftWidth_pos(μ:ℚ)(ht:0<τ)(ha:0<α):
  0<shiftWidth μ τ α:=by
 unfold shiftWidth discreteWidth
 split<;>positivity
theorem shiftedRetained(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*shiftWidth μ τ a*(τ-a)):=by
 unfold shiftWidth
 split
 next hc=>exact discreteRetained ht hz hμ hc hh hl hu ha hl' hs
 exact strongRetained ht hz hμ hh hl hu ha hl' hs
/-- The local retention ratio dominates the difference of the two squared multiplicities. -/
theorem width_ratio(hμ:0<μ)(hk:0<α)(ha:α≤β)(hb:β≤τ):
  (τ*τ-β*β)*(μ*shiftWidth μ τ α*(τ-α)) ≤
   μ*shiftWidth μ τ β*(τ-β)*(τ*τ):=by
 have hτ:=hk.trans_le (ha.trans hb)
 have hw:(τ+β)*shiftWidth μ τ α≤ shiftWidth μ τ β*(τ+α):=by
  unfold shiftWidth discreteWidth
  split<;>nlinarith only[mul_le_mul_of_nonneg_left ha hτ.le]
 have h:=mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha.trans hb))
 have h':(τ+α)*(τ-α)≤τ*τ:=by nlinarith only[sq_nonneg α]
 have hc:=mul_le_mul_of_nonneg_left h' (shiftWidth_pos μ hτ (hk.trans_le ha)).le
 rw[mul_assoc (shiftWidth μ τ β)] at h
 have hh:=mul_le_mul_of_nonneg_left (h.trans hc) (sub_nonneg.mpr hb)
 linarith only[mul_le_mul_of_nonneg_left hh hμ.le]
theorem Local.facet(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:Guarded E δ h a)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*shiftWidth μ τ a*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (shiftWidth_pos μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₃:=hv.sloped hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(shiftedRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
 let F:=(parts h).filter (fun f=>0<lift v μ z f)
 have ha':∃f∈F,a<copies h f:=by
  unfold free at ht'
  push Not at ht'
  obtain⟨f,hf,hg,hb⟩:=ht'
  exact⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
 obtain⟨g,hg,hb⟩:=ha'
 obtain⟨f,hf,hmax⟩:=exists_max_image F (copies h) ⟨g,hg⟩
 have hb':=hb.trans_le (hmax g hg)
 obtain⟨hf,hg⟩:=mem_filter.mp hf
 have hfree:free v μ z h (copies h f):=fun j hj pos=>
  hmax j (mem_filter.mpr ⟨hj,pos⟩)
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb'))
 have hm':=(moving_gain_capped (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ≤(⌈τ⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(copies h f:ℚ)≤τ
 · rw[min_eq_right (ht''.trans hcast)] at hm'
   have hr:=(shiftedRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=width_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤copies h f) ht''
   have hz₂:(τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ)≤x/(μ*shiftWidth μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=le_of_not_ge ht''
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
  ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))
end Aster71.Gauge
end
end FacetToll
section FacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
def sharpened(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*shiftWidth μ τ k*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)
variable{d₀:Derivation ℤ E E}
theorem Setting.facet[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hguard:Guarded E δ h k)
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤ sharpened l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let I:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₀.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=filter_subset ..
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
 have hg:=hd.growth hb.scene.standard hb.model.law hs ht hcap
 have he:=collision_ne hh (hlen.trans_lt hl) l
 have he':=moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
  (collision_space E hh hlen) he hsI
 have hy:=hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
  (moving_space E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[charge_add,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=moving δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*shiftWidth μ τ k*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ,hne⟩:=mem_filter.mp hI
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.facet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   hguard hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=shiftWidth_pos μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,sharpened,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end Aster71.Deck
end
end FacetDeck
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
section JetPulse
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
private theorem auction_pulse_shift_discrete(f g:Polynomial Φ)(z:Φ):
  pulse f g=resultant (taylor z f) (taylor z (if f=g then derivative g else g))
   f.natDegree g.natDegree:=
 (resultant_shift f (partner_degree f g) z).symm
theorem auctionJet_second(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/22)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (taylor_ne z hf)
 have he':=gain_eq hμ v z f
 rw[gain,←he] at he'
 have hv:=(price_shift hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=jump_score hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
theorem auctionJet_diag(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/22)
  (hf:f≠0):
  Holds v (pulse f f)
   (price v μ z f f+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z f)) +
    μ*(lift v μ z f-2*(smallPart (lift v μ z f))^2 -
     (lift v μ z f-smallPart (lift v μ z f))^2/22)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(pulse_plain hz hμ hf).mono ?_
   rw[smallPart,ite_eq_left h,price,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[smallPart,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 22 with ht|ht
 · have hl:=auctionJet_second hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=discrete_shift hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.derivative_form (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[auction_pulse_shift_discrete f f z,ite_eq_left rfl,taylor_derivative]
   refine(resultant_price hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[price,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl,ht]
 refine(pulse_price hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem auctionJet_pair(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/22)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  Holds v (pulse f g)
   (price v μ z f g+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=discrete_shift hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=discrete_shift hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[auction_pulse_shift_discrete f g z,ite_eq_right (Ne.symm hne)]
     refine(resultant_price hp hq zero_le_one).mono ?_
     rw[price,ite_eq_right hne,smallPart,ite_eq_left hx,smallPart,ite_eq_left hy]
     have hn:=mul_nonneg (lift_nonneg hz hμ hf) (lift_nonneg hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[smallPart,ite_eq_right hy,mul_zero,add_zero] using pulse_price hz hμ hf hg
 simpa only[smallPart,ite_eq_right hx,zero_mul,mul_zero,add_zero] using pulse_price hz hμ hf hg
end Aster71.Gauge
end
end JetPulse
section JetLoss
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
theorem auctionJet_loss{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/22))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/21:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/22)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/22):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/22 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/21
 nlinarith only[hs,sq_nonneg (22*(U-q)+V)]
theorem auctionJet_base(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/22)(hh:h≠0)(hl:h.natDegree≤l):
  Holds v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/21)):=by
 let liftSum:=fun f=>(copies h f:ℚ)*lift v μ z f
 let S:=fun f=>(copies h f:ℚ)*smallPart (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/22
 let D:=fun f=>(copies h f:ℚ)*liftSum f-T f
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((auctionJet_diag hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((auctionJet_pair hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,total_price _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(copies h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/21:=by
  rw[lift_sum v μ z hh]
  apply auctionJet_loss (parts h) liftSum S a
  intro f hf
  have hx:=lift_nonneg hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=small_limits hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,smallPart,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(copies h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (copies h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def auctionJetWidth(τ k:ℚ):=(20*τ+22*k)/21
theorem auctionJetRetained(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/22)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*auctionJetWidth τ a*(τ-a)):=by
 refine(auctionJet_base ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[gain_eq hμ,gain,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤40*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 40*τ+2*a≤42*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold auctionJetWidth
 linarith only[h₁,h₂,h₃]
end Aster71.Gauge
end
end JetLoss
section RadPulse
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
theorem auctionRad_second(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/30)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (taylor_ne z hf)
 have he':=gain_eq hμ v z f
 rw[gain,←he] at he'
 have hv:=(price_shift hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=jump_score hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
theorem auctionRad_diag(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/30)
  (hf:f≠0):
  Holds v (pulse f f)
   (price v μ z f f+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z f)) +
    μ*(lift v μ z f-2*(smallPart (lift v μ z f))^2 -
     (lift v μ z f-smallPart (lift v μ z f))^2/30)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(pulse_plain hz hμ hf).mono ?_
   rw[smallPart,ite_eq_left h,price,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[smallPart,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 30 with ht|ht
 · have hl:=auctionRad_second hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=discrete_shift hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.derivative_form (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[auction_pulse_shift_discrete f f z,ite_eq_left rfl,taylor_derivative]
   refine(resultant_price hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[price,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl,ht]
 refine(pulse_price hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem auctionRad_pair(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/30)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  Holds v (pulse f g)
   (price v μ z f g+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=discrete_shift hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=discrete_shift hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[auction_pulse_shift_discrete f g z,ite_eq_right (Ne.symm hne)]
     refine(resultant_price hp hq zero_le_one).mono ?_
     rw[price,ite_eq_right hne,smallPart,ite_eq_left hx,smallPart,ite_eq_left hy]
     have hn:=mul_nonneg (lift_nonneg hz hμ hf) (lift_nonneg hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[smallPart,ite_eq_right hy,mul_zero,add_zero] using pulse_price hz hμ hf hg
 simpa only[smallPart,ite_eq_right hx,zero_mul,mul_zero,add_zero] using pulse_price hz hμ hf hg
end Aster71.Gauge
end
end RadPulse
section RadLoss
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
theorem auctionRad_loss{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/30))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/29:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/30)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/30):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/30 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/29
 nlinarith only[hs,sq_nonneg (30*(U-q)+V)]
theorem auctionRad_base(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/30)(hh:h≠0)(hl:h.natDegree≤l):
  Holds v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/29)):=by
 let liftSum:=fun f=>(copies h f:ℚ)*lift v μ z f
 let S:=fun f=>(copies h f:ℚ)*smallPart (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/30
 let D:=fun f=>(copies h f:ℚ)*liftSum f-T f
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((auctionRad_diag hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((auctionRad_pair hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,total_price _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(copies h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/29:=by
  rw[lift_sum v μ z hh]
  apply auctionRad_loss (parts h) liftSum S a
  intro f hf
  have hx:=lift_nonneg hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=small_limits hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,smallPart,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(copies h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (copies h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def auctionRadWidth(τ k:ℚ):=(28*τ+30*k)/29
theorem auctionRadRetained(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/30)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*auctionRadWidth τ a*(τ-a)):=by
 refine(auctionRad_base ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[gain_eq hμ,gain,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤56*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 56*τ+2*a≤58*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold auctionRadWidth
 linarith only[h₁,h₂,h₃]
end Aster71.Gauge
end
end RadLoss
section SinglePulse
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
theorem single_second(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/40)
  (hf:f≠0)(h:1<lift v μ z f):2≤lift v μ z f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ (taylor_ne z hf)
 have he':=gain_eq hμ v z f
 rw[gain,←he] at he'
 have hv:=(price_shift hz hμ hf).plain i hi
 by_cases hu:2≤ i
 · apply le_of_mul_le_mul_left _ hμ
   have hu':(2:ℚ)≤ i:=by exact_mod_cast hu
   linarith only[mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
 have hi':(i:ℚ)≤1:=by exact_mod_cast (show i≤1 by omega)
 have hg:=jump_score hf (show score v 0 f<v.val ((taylor z f).coeff i) by
  linarith only[mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
 apply le_of_mul_le_mul_left _ hμ
 linarith only[hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]
theorem single_diag(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/40)
  (hf:f≠0):
  Holds v (pulse f f)
   (price v μ z f f+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z f)) +
    μ*(lift v μ z f-2*(smallPart (lift v μ z f))^2 -
     (lift v μ z f-smallPart (lift v μ z f))^2/40)):=by
 rcases le_or_gt (lift v μ z f) 1 with h|h
 · refine(pulse_plain hz hμ hf).mono ?_
   rw[smallPart,ite_eq_left h,price,ite_eq_left rfl]
   exact le_of_eq (by ring)
 rw[smallPart,ite_eq_right (not_le.mpr h)]
 rcases le_or_gt (lift v μ z f) 40 with ht|ht
 · have hl:=single_second hz hμ hc hf h
   have hl':=(lt_trans zero_lt_one h)
   have hp:=discrete_shift hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
   have hd:=hp.derivative_form (inv_pos.mpr hl')
   rw[max_eq_right (sub_nonneg.mpr h.le)] at hd
   rw[auction_pulse_shift_discrete f f z,ite_eq_left rfl,taylor_derivative]
   refine(resultant_price hp hd (inv_nonneg.mpr hl'.le)).mono ?_
   rw[price,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
   have hh:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
   have hh':=mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
   linarith only[hh,hh',hl,ht]
 refine(pulse_price hz hμ hf hf).mono ?_
 rw[zero_mul,mul_zero,add_zero]
 refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
 nlinarith only[mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]
theorem single_pair(hz:Holds v z 0)(hμ:0<μ)(hc:μ≤1/40)
  (hf:f≠0)(hg:g≠0)(hne:g≠f):
  Holds v (pulse f g)
   (price v μ z f g+μ*(smallPart (lift v μ z f)*smallPart (lift v μ z g))):=by
 by_cases hx:lift v μ z f≤1
 · by_cases hy:lift v μ z g≤1
   · have hp:=discrete_shift hz hμ hf (zero_le_one:(0:ℚ)≤1) (by simpa using hx)
     have hq:=discrete_shift hz hμ hg (zero_le_one:(0:ℚ)≤1) (by simpa using hy)
     rw[auction_pulse_shift_discrete f g z,ite_eq_right (Ne.symm hne)]
     refine(resultant_price hp hq zero_le_one).mono ?_
     rw[price,ite_eq_right hne,smallPart,ite_eq_left hx,smallPart,ite_eq_left hy]
     have hn:=mul_nonneg (lift_nonneg hz hμ hf) (lift_nonneg hz hμ hg)
     linarith only[mul_le_mul_of_nonneg_right hc hn,hn]
   simpa only[smallPart,ite_eq_right hy,mul_zero,add_zero] using pulse_price hz hμ hf hg
 simpa only[smallPart,ite_eq_right hx,zero_mul,mul_zero,add_zero] using pulse_price hz hμ hf hg
end Aster71.Gauge
end
end SinglePulse
section SingleLoss
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{Φ:Type} [Field Φ]{f g h:Polynomial Φ}{a b i k l m n:ℕ}{z:Φ}
variable{v:Scale Φ}{μ τ α β η:ℚ}
theorem single_loss{ι:Type}(I:Finset ι)(liftSum S:ι→ℚ)(q:ℚ)
  (h:∀i∈I,0≤S i∧S i≤liftSum i∧S i≤q):
  (∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40))-(∑i∈I,S i)^2 ≤
   q^2+((∑i∈I,liftSum i)-q)^2/39:=by
 classical
 let U:= ∑i∈I,S i
 let V:= ∑i∈I,(liftSum i-S i)
 have hv:V=(∑i∈I,liftSum i)-U:=sum_sub_distrib liftSum S
 have hn (i) (hi:i∈I):0≤liftSum i-S i:=sub_nonneg.mpr (h i hi).2.1
 have hs:(∑i∈I,(2*(S i)^2+(liftSum i-S i)^2/40)) ≤
   ∑i∈I,(2*q*S i+V*(liftSum i-S i)/40):=by
  refine sum_le_sum fun i hi=> ?_
  have h₁:=mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
  have h₂:=mul_le_mul_of_nonneg_right (show liftSum i-S i≤V from single_le_sum hn hi) (hn i hi)
  nlinarith only[h₁,h₂]
 conv_rhs at hs=>rw[sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
 change _≤2*q*U+V*V/40 at hs
 have he:(∑i∈I,liftSum i)=U+V:=by linarith only[hv]
 rw[he]
 change _-U^2≤q^2+(U+V-q)^2/39
 nlinarith only[hs,sq_nonneg (40*(U-q)+V)]
theorem single_base(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/40)(hh:h≠0)(hl:h.natDegree≤l):
  Holds v (collision h l) (2*l*score v 0 h +
   μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/39)):=by
 let liftSum:=fun f=>(copies h f:ℚ)*lift v μ z f
 let S:=fun f=>(copies h f:ℚ)*smallPart (lift v μ z f)
 let T:=fun f=>2*(S f)^2+(liftSum f-S f)^2/40
 let D:=fun f=>(copies h f:ℚ)*liftSum f-T f
 have hp:Holds v (cluster h)
   (∑f∈parts h,∑g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
    μ*(S f*S g)+(if g=f then μ*D f else 0))):=by
  unfold cluster
  refine Holds.prod fun f hf=>Holds.prod fun g hg=> ?_
  by_cases he:g=f
  · subst g
    rw[ite_eq_left rfl]
    refine((single_diag hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
    unfold D T S liftSum
    push_cast
    exact le_of_eq (by ring)
  rw[ite_eq_right he,add_zero]
  refine((single_pair hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)
 have hd (f) (hf:f∈parts h):
   (∑g∈parts h,if g=f then μ*D f else 0)=μ*D f:=by rw[sum_ite_eq',ite_eq_left hf]
 have hS:(∑f∈parts h,∑g∈parts h,μ*(S f*S g))=μ*(∑f∈parts h,S f)^2:=by
  simp_rw [←mul_sum]
  rw[←sum_mul,pow_two]
 simp only[sum_add_distrib] at hp
 rw[sum_congr rfl hd,total_price _ _ _ hh,hS,←mul_sum] at hp
 have hD:(∑f∈parts h,D f)=(∑f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) -
   (∑f∈parts h,T f):=sum_sub_distrib (fun f=>(copies h f:ℚ)*liftSum f) T
 rw[hD] at hp
 refine(((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have hT:(∑f∈parts h,T f)-(∑f∈parts h,S f)^2 ≤
   (a:ℚ)^2+(lift v μ z h-a)^2/39:=by
  rw[lift_sum v μ z hh]
  apply single_loss (parts h) liftSum S a
  intro f hf
  have hx:=lift_nonneg hz hμ (good hh hf).1.ne_zero
  obtain⟨h₁,h₂,h₃⟩:=small_limits hx
  refine⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
  rcases hx.eq_or_lt with he|he
  · unfold S
    rw[←he,smallPart,ite_eq_left zero_le_one,mul_zero]
    positivity
  have ha:(copies h f:ℚ)≤a:=by exact_mod_cast ht f hf he
  exact(mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (copies h f))).trans
   (by simpa using ha)
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (total_nonpos v hh)
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hT hμ.le,h₂]
def singleWidth(τ k:ℚ):=(38*τ+40*k)/39
theorem singleRetained(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hc:μ≤1/40)(hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*singleWidth τ a*(τ-a)):=by
 refine(single_base ht hz hμ hc hh hl).mono ?_
 have hw:μ*τ≤score v 0 h+μ*lift v μ z h:=by rw[gain_eq hμ,gain,add_sub_cancel];exact hs
 have hn:=(Nat.cast_nonneg (α:=ℚ) a).trans ha
 have h₁:=mul_le_mul_of_nonneg_left hw (show 0≤76*τ+2*a by positivity)
 have h₂:=mul_le_mul_of_nonneg_right (show 76*τ+2*a≤78*(l:ℚ) by linarith only[ha,hl']) hu
 have h₃:=mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
 unfold singleWidth
 linarith only[h₁,h₂,h₃]
end Aster71.Gauge
end
end SingleLoss
section FacetToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def auctionWidth(μ τ k:ℚ):=
 if μ≤1/40 then discreteWidth τ k else if μ≤1/30 then auctionRadWidth τ k else if μ≤1/22 then auctionJetWidth τ k else 2*k
theorem auctionWidth_pos(μ:ℚ)(ht:0<τ)(ha:0<α):
  0<auctionWidth μ τ α:=by
 unfold auctionWidth discreteWidth auctionJetWidth auctionRadWidth
 split_ifs<;>positivity
theorem auctionRetained(ht:free v μ z h a)(hz:Holds v z 0)(hμ:0<μ)
  (hh:h≠0)(hl:h.natDegree≤l)(hu:0≤score v 0 h)
  (ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:μ*τ≤score v μ (taylor z h)):
  Holds v (collision h l) (μ*auctionWidth μ τ a*(τ-a)):=by
 unfold auctionWidth
 split
 next hc=>exact singleRetained ht hz hμ hc hh hl hu ha hl' hs
 split
 next hr=>exact auctionRadRetained ht hz hμ hr hh hl hu ha hl' hs
 split
 next hj=>exact auctionJetRetained ht hz hμ hj hh hl hu ha hl' hs
 exact strongRetained ht hz hμ hh hl hu ha hl' hs
/-- The local retention ratio dominates the difference of the two squared multiplicities. -/
theorem auction_ratio(hμ:0<μ)(hk:0<α)(ha:α≤β)(hb:β≤τ):
  (τ*τ-β*β)*(μ*auctionWidth μ τ α*(τ-α)) ≤
   μ*auctionWidth μ τ β*(τ-β)*(τ*τ):=by
 have hτ:=hk.trans_le (ha.trans hb)
 have hw:(τ+β)*auctionWidth μ τ α≤auctionWidth μ τ β*(τ+α):=by
  unfold auctionWidth discreteWidth auctionJetWidth auctionRadWidth
  split_ifs<;>nlinarith only[mul_le_mul_of_nonneg_left ha hτ.le]
 have h:=mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha.trans hb))
 have h':(τ+α)*(τ-α)≤τ*τ:=by nlinarith only[sq_nonneg α]
 have hc:=mul_le_mul_of_nonneg_left h' (auctionWidth_pos μ hτ (hk.trans_le ha)).le
 rw[mul_assoc (auctionWidth μ τ β)] at h
 have hh:=mul_le_mul_of_nonneg_left (h.trans hc) (sub_nonneg.mpr hb)
 linarith only[mul_le_mul_of_nonneg_left hh hμ.le]
end Aster71.Gauge
end
end FacetToll
section FacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
def auctionCost(l k:ℕ)(μ τ M N:ℚ):=
 (l:ℚ)+2*l*M/(μ*auctionWidth μ τ k*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)
variable{d₀:Derivation ℤ E E}
end Aster71.Deck
end
end FacetDeck
end
