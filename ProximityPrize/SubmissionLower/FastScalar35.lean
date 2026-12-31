import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import ProximityPrize.SubmissionLower.FastScalar28
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {δ:ℕ}
def hot (a w m:ℕ):=
  let n:=max m (a+2*w)
  decide (costFast a w n≤n*massFast a w-degFast a w)
theorem hot_sound (ha:w≤a) (h:hot a w m=true) :
    ∃ n,m≤n∧Contact.Balanced a w n:=by
  let n:=max m (a+2*w)
  refine ⟨n,le_max_left ..,le_max_right ..,?_⟩
  have hd:1*a≤n:=by unfold n;omega
  rw [cost_fast ha,linear_fast ha hd,one_mul]
  exact of_decide_eq_true h
end Aster71.Biv
end
end
section
set_option autoImplicit false
section CrestScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def uniform (α:k):Form k →ₐ[Polynomial k] Form k:=
  aeval fun i:Coord=> lineX α^2*xx i
def crown (α β:k):Form k →ₐ[Polynomial k] Form k:=
  aeval ![lineX α*cc (Polynomial.C β)+xx 0+lineX α*xx 1 +
    lineX α^2*xx 2+lineX α^3*xx 3,xx 0,-2*xx 1,6*xx 2]
theorem q619 (α:k) (i:Coord):uniform α (xx i)=lineX α^2*xx i:=aeval_X _ _
theorem crown_X (α β:k) (i:Coord) :
    crown α β (xx i)= ![lineX α*cc (Polynomial.C β)+xx 0+lineX α*xx 1 +
      lineX α^2*xx 2+lineX α^3*xx 3,xx 0,-2*xx 1,6*xx 2] i:=aeval_X _ _
theorem q1250 (α β:k) (i:Coord) :
    uniform α (crown α β (xx i))=lineX α ^ slope i*tube α β (xx i):=by
  rw [crown_X,tube_X]
  fin_cases i <;> simp [q619,lead,slope,lineX,algHom_C,map_ofNat] <;> ring
theorem q1251 (α:k) (x:Shape) (P:Polynomial k) :
    uniform α (monomial x P)=monomial x (localX α^(2*x.degree)*P):=by
  have he: ∑ i:Coord,2*x i=2*x.degree:=by rw [deg_eq];simp [Fin.sum_univ_succ];ring
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (uniform α),q619,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,lineX,map_pow]
  ring
theorem q1249 (α:k) (F:Form k) (x:Shape) :
    (uniform α F).coeff x=localX α^(2*x.degree)*F.coeff x:=by
  conv=> lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [q1251,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h=> rw [notMem_support_iff.mp h,mul_zero]
theorem q1248 (α β:k) (x:Shape) (P:Polynomial k) :
    uniform α (crown α β (monomial x P)) =
      lineX α ^ Finsupp.weight slope x*tube α β (monomial x P):=by
  have he: ∑ i:Coord,slope i*x i=Finsupp.weight slope x:=by
    rw [slope_eq,deg_eq];simp [Fin.sum_univ_succ,slope];ring
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul,map_prod,map_pow,q1250,algHom_C,AlgHom.commutes,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
  ring
def leadingBox (α:k) (H:Form k):Form k:=
  ∑ x∈H.support,lineX α ^ (topSlope H-Finsupp.weight slope x)*monomial x (H.coeff x)
theorem q1246 (α β:k) (H:Form k) :
    uniform α (crown α β (leadingBox α H))=lineX α ^ topSlope H*tube α β H:=by
  conv=> rhs;arg 2;rw [H.as_sum]
  rw [map_sum,mul_sum,leadingBox,map_sum,map_sum]
  refine sum_congr rfl fun x hx=> ?_
  have ht:Finsupp.weight slope x≤topSlope H:=
    Finset.le_sup (f:=fun x:Shape=> Finsupp.weight slope x) hx
  rw [map_mul,map_mul,q1248,←mul_assoc,map_pow,map_pow,lineX,algHom_C,algebraMap_eq,
    algHom_C,algebraMap_eq,←pow_add,Nat.sub_add_cancel ht]
theorem q1245 (h:lineX α^m∣tube α β H) (hy:2*y.degree< topSlope H+m) :
    localX α∣(crown α β (leadingBox α H)).coeff y:=by
  have hp:lineX α^(topSlope H+m)∣uniform α (crown α β (leadingBox α H)):=by
    rw [q1246,pow_add];exact mul_dvd_mul (dvd_refl _) h
  have ht:=q122.mp hp y
  rw [q1249] at ht
  have hd:=(pow_dvd_pow (localX α) hy).trans ht
  rw [pow_succ] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hd
end Aster71.Bevel
end
end CrestScale
section CrestRoot
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def collapsed (x:Shape):Shape:=
  Finsupp.single 0 (x 0+x 1)+Finsupp.single 1 (x 2)+Finsupp.single 2 (x 3)
theorem q1247 (hs:Finsupp.weight slope x=Finsupp.weight slope y)
    (he:collapsed x=collapsed y):x=y:=by
  have a:=DFunLike.congr_fun he 0
  have b:=DFunLike.congr_fun he 1
  have c:=DFunLike.congr_fun he 2
  simp [collapsed] at a b c
  rw [slope_eq,slope_eq,deg_eq,deg_eq] at hs
  ext i
  fin_cases i <;> simp <;> omega
theorem q1244 (x:Shape):(collapsed x).degree=x.degree:=by
  rw [deg_eq,deg_eq]
  simp [collapsed]
local notation "Ck" => MvPolynomial.C (σ:=Coord) (R:=k)
local notation "Xk" => MvPolynomial.X (R:=k) (σ:=Coord)
theorem q617 (α β:k) (x:Shape) (p:Polynomial k) :
    MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (monomial x p)) =
    monomial (collapsed x) (p.eval α*(-2:k)^(x 2)*6^(x 3)):=by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  have h₀:crown α β (xx 0)=lineX α*cc (Polynomial.C β)+xx 0+lineX α*xx 1 +
      lineX α^2*xx 2+lineX α^3*xx 3:=crown_X α β 0
  have h₁:crown α β (xx 1)=xx 0:=crown_X α β 1
  have h₂:crown α β (xx 2)= -2*xx 1:=crown_X α β 2
  have h₃:crown α β (xx 3)=6*xx 2:=crown_X α β 3
  have h₄:(∏ n:Coord,xx n ^ x n)=xx 0^x 0*xx 1^x 1*xx 2^x 2*xx 3^x 3:=by
    simp [Fin.prod_univ_succ,mul_assoc]
  rw [h₄]
  simp only [map_mul,map_pow,h₀,h₁,h₂,h₃,algHom_C,algebraMap_eq]
  simp [lineX,localX,map_ofNat,mul_pow]
  rw [←neg_mul,mul_pow,show (-2:MvPolynomial Coord k)=Ck (-2) by rw [map_neg,map_ofNat],
    show (6:MvPolynomial Coord k)=Ck 6 by rw [map_ofNat]]
  simp only [←map_pow,MvPolynomial.X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,
    one_mul,mul_one,collapsed,Finsupp.single_add,add_assoc,mul_assoc]
theorem fold_at (hx:x∈H.support) (ht:Finsupp.weight slope x=topSlope H)
    (α β:k) :
    (MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (leadingBox α H))).coeff (collapsed x)=
      (H.coeff x).eval α*(-2:k)^(x 2)*6^(x 3):=by
  let ρ:=MvPolynomial.map (σ:=Coord) (Polynomial.evalRingHom α)
  have hl:ρ (lineX α)=0:=by simp [ρ,lineX,localX]
  change (ρ _).coeff _=_
  rw [leadingBox,map_sum,map_sum,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem x hx]
  · rw [ht,Nat.sub_self,pow_zero,one_mul]
    exact (congrArg (fun f:MvPolynomial Coord k=> f.coeff (collapsed x))
      (q617 α β x (H.coeff x))).trans ((coeff_monomial _ _ _).trans (ite_eq_left rfl))
  intro y hy hn
  have hs:Finsupp.weight slope y≤topSlope H:=
    Finset.le_sup (f:=fun x:Shape=> Finsupp.weight slope x) hy
  rcases lt_or_eq_of_le hs with hv|hv
  · have h₀:ρ (crown α β (lineX α))=0:=by rw [lineX,algHom_C,algebraMap_eq];exact hl
    rw [map_mul,map_mul,map_pow,map_pow,h₀,zero_pow (Nat.sub_pos_of_lt hv).ne',zero_mul];simp
  rw [hv,Nat.sub_self,pow_zero,one_mul]
  have h₁:collapsed y≠collapsed x:=fun h=> hn (q1247 (hv.trans ht.symm) h)
  unfold ρ
  rw [q617,coeff_monomial]
  split <;> first | contradiction | rfl
theorem q618 [CharP k 2130706433] (h:lineX α^m∣tube α β H)
    (hx:x∈H.support) (ht:Finsupp.weight slope x=topSlope H) (hv:x 0< m) :
    localX α∣H.coeff x:=by
  have hp:2*(collapsed x).degree< topSlope H+m:=by
    rw [q1244,←ht,slope_eq,deg_eq];omega
  have he:=q1245 h hp
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at he ⊢
  have hh:=fold_at hx ht α β
  rw [MvPolynomial.coeff_map,Polynomial.coe_evalRingHom,he] at hh
  have hu:(2:k)≠0:=by
    rw [←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 2).mp (by decide)
  have hw:(6:k)≠0:=by
    rw [←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 6).mp (by decide)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hw))).resolve_right
    (pow_ne_zero _ (neg_ne_zero.mpr hu))
end Aster71.Bevel
end
end CrestRoot
section CrestBound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {ι:Type} {pin msg:ι→k} {μ:ι→ℕ}
variable [Fintype ι] [CharP k 2130706433]
theorem q363 (hi:Function.Injective pin) (hc:Fintype.card ι=262144)
    (hp: ∀ i,Precision (pin i) (msg i) H (μ i))
    (hx:x∈H.support) (ht:Finsupp.weight slope x=topSlope H) (hv:x 0< m) (d:ℕ) :
    262144+d*x.degree≤(∑ i,(m-μ i))+altitude d H:=by
  let v:=fun i=> if x 0< μ i then 1 else (0:ℕ)
  have hv':262144≤(∑ i,(m-μ i))+ ∑ i,v i:=by
    have he:262144= ∑ _i:ι,(1:ℕ):=by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _=> by unfold v;split <;> omega)
  have hr:=q128 (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=> by
    unfold v
    split
    · rw [pow_one];exact q618 (hp i).divides hx ht ‹_›
    rw [pow_zero];exact one_dvd _)
  have hh:=Raw.ceiling d H x hx
  omega
end Aster71.Bevel
end
end CrestBound
end
section
set_option autoImplicit false
section DoubleStore
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable {P S U:Labels k} {D:Polynomial k} {ι:Type}
  {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def store (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (D:Polynomial k)
    (π:Labels k →ₗ[k] Labels k) (l a w z q₀ r₀ d n:ℕ):=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n)) (LinearMap.mulLeft k (LC H)) π
theorem in_store:P∈store pin msg μ H D π l a w z q₀ r₀ d n ↔
    P∈Banner.palette l (reserveC pin msg μ H a w z q₀ d n) ∧
      ∃ S∈shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀),π P-LC H*S∈atPole D a:=by
  unfold store
  exact q235 (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
    (LinearMap.mulLeft k (LC H)) π P
theorem store_sub:store pin msg μ H D π l a w z q₀ r₀ d n≤archive pin msg μ H D π l a w d n:=by
  intro P hp
  obtain ⟨hP,S,hS,he⟩:=in_store.mp hp
  refine q127.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩
instance store_finite:Module.Finite k (store pin msg μ H D π l a w z q₀ r₀ d n):=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub
end Aster71.DoubleCut
end
end
end DoubleStore
section DoubleCash
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable {P S U:Labels k} {D:Polynomial k} {ι:Type}
  {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ r₀ b u n L h:ℕ):=
  (l+1)*(n*count a w z q₀+L*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree (a-b) (w-u) (z-2) (q₀-r₀)+
    h*depth (a-b) (w-u) (z-2) (q₀-r₀))+h*poles (a-b) (w-u) (z-2) (q₀-r₀)
def debitC (l a w z q₀ r₀ b u n h δ c:ℕ):=
  (l+1)*(n*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree a w z q₀+h*depth a w z q₀+262144*δ+c)+h*poles a w z q₀
variable [Fintype ι] [CharP k 2130706433]
end Aster71.DoubleCut
end
end
end DoubleCash
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable {P S U:Labels k} {D:Polynomial k} {ι:Type}
  {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B:Type} [CommSemiring B] (F:MvPolynomial Coord B):=
  weightedTotalDegree tag F
def multipleC (H:Form k) (a w z q₀ r₀ d n:ℕ):=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z q₀ r₀ d n):=by
  unfold multipleC
  infer_instance
variable {V:Submodule k (Labels k)}
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M:Type} [AddCommGroup M] [Module E M] {ρ:Labels k→M}
  {V:Submodule k (Labels k)} {bill:ℕ→ℕ}
variable {cap:ℕ→Submodule E M} {fees bdr:ℕ→ℕ}
end Aster71.DoubleCut
end
end
end
section
set_option autoImplicit false
section DoubleStrip
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def rate (r₀:ℕ) (i:Coord):=if r₀=2 then 2*tag i else Banner.scale i
def mark (r₀:ℕ) (x:Shape):=Finsupp.weight (rate r₀) x
def stripC (a w z q₀ r₀ r:ℕ):=(Hinge.pool a w z q₀).filter (fun x=> mark r₀ x<r)
def tailBoxC (E:Type) [Field E] (a w z q₀ r₀ r:ℕ):=
  restrictSupport E (↑(stripC a w z q₀ r₀ r):Set Shape)
instance tail_finite_spaceC:Module.Finite E (tailBoxC E a w z q₀ r₀ r):=
  Module.Finite.of_basis (basisRestrictSupport E _)
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def tailViewC (φ:MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ r:ℕ):=
  (tailBoxC E a w z q₀ r₀ r).map φ.toLinearMap
instance view_finiteC:Module.Finite E (tailViewC φ a w z q₀ r₀ r):=by
  unfold tailViewC
  infer_instance
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def roofC (φ:MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ t:ℕ):=
  Banner.palette l (tailViewC φ a w z q₀ r₀ t)
instance roof_finiteC:Module.Finite E (roofC φ l a w z q₀ r₀ t):=palette_finite
end Aster71.DoubleCut
end
end
end DoubleStrip
section DoubleInterpolation
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable {P S U:Labels k} {D:Polynomial k} {ι:Type}
  {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable {L:Type} [Field L] [Algebra E L] {φ:MvPolynomial Coord E →ₐ[E] L}
variable {bdr:ℕ→ℕ}
structure Funded (b u L h l a w z q₀ r₀ m e δ c:ℕ):Prop where
  meter:MeterC b u a w z q₀ r₀ m e δ
  labels:a≤l
  whole:L+131071*(a-b)≤limitAt (131071+h) L m e
  extra:debitC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) L h
variable [Fintype ι] [CharP k 2130706433]
end Aster71.DoubleCut
end
end
end DoubleInterpolation
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def stripC (a w z r:ℕ):=(Contact.entries a w z).filter (fun x=> Banner.tail x<r)
def tailBoxC (E:Type) [Field E] (a w z r:ℕ):=
  restrictSupport E (↑(stripC a w z r):Set Shape)
instance tail_finite_spaceC:Module.Finite E (tailBoxC E a w z r):=
  Module.Finite.of_basis (basisRestrictSupport E _)
end Aster71.Clipped
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def tailViewC (φ:MvPolynomial Coord E →ₐ[E] L) (a w z r:ℕ):=
  (tailBoxC E a w z r).map φ.toLinearMap
instance view_finiteC:Module.Finite E (tailViewC φ a w z r):=by
  unfold tailViewC
  infer_instance
end Aster71.Clipped
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def roofC (φ:MvPolynomial Coord E →ₐ[E] L) (l a w z t:ℕ):=
  Banner.palette l (tailViewC φ a w z t)
instance roof_finiteC:Module.Finite E (roofC φ l a w z t):=palette_finite
end Aster71.Clipped
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {P S U:Labels k} {D:Polynomial k} {ι:Type}
  {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable {L:Type} [Field L] [Algebra E L] {φ:MvPolynomial Coord E →ₐ[E] L}
variable {bdr:ℕ→ℕ}
structure Funded (b u L h l a w z m e δ c:ℕ):Prop where
  meter:MeterC b u a w z m e δ
  large:Fits a w z
  small:Fits (a-b) (w-u) (z-2)
  labels:a≤l
  whole:L+131071*(a-b)≤limitAt (131071+h) L m e
  extra:debitC l a w z b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z b u (limitAt (131071+h) L m e) L h
variable [Fintype ι] [CharP k 2130706433]
end Aster71.Clipped
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {L₀ L₁ t₀:ℕ}
open Banner
variable {P S U:Labels k} {D:Polynomial k} {ι:Type}
  {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable {L:Type} [Field L] [Algebra E L] {φ:MvPolynomial Coord E →ₐ[E] L}
variable {bdr:ℕ→ℕ}
structure Funded (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
  meter:MeterC b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
  labels:a≤l
  root:a≤L₀
  rest:a-b≤L₀-L₁
  whole:L+131071*(a-b)≤limitAt (131071+h) L m e
  extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h
variable [Fintype ι] [CharP k 2130706433]
end Aster71.Bevel
end
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
variable {L δ i' h' k':ℕ}
def fitsTest (a w z:ℕ):=
  decide (w≤a∧3*(z+1)≤w∧poleFast (a-(z+1)) (w-3*(z+1))≤poleFast a w)
theorem q620 (h:fitsTest a w z=true):Clipped.Fits a w z:=by
  rw [fitsTest,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2⟩
def hotC (a w z:ℕ):=
  let n:=a+2*w
  let v:=w-3*(z+1)
  decide (2*w≤a∧3*(z+1)≤w ∧
    costFast a w n=n*massFast a w-1*degFast a w ∧
    costFast (a-z-1) v n=n*massFast (a-z-1) v-1*degFast (a-z-1) v)
theorem q1252 (h:hotC a w z=true):BalancedC a w z (a+2*w):=by
  simp only [hotC,decide_eq_true_eq] at h
  obtain ⟨ha,hw,h₁,h₂⟩:=h
  exact ⟨le_rfl,Trim.balance ha (n:=w-3*(z+1)) (by omega) rfl h₁ h₂⟩
end Aster71.Swell
end
end
section
set_option autoImplicit false
namespace Aster71.Hinge
open Finset
variable {a w p P R b m k v r t j u δ:ℕ}
end Aster71.Hinge
end
