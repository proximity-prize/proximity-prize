import ProximityPrize.SubmissionLower.FastScalar20
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
section
set_option autoImplicit false
section DoubleReserve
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
def stock (k:Type) [Field k] (a w l q₀ d n:ℕ):=
  seriesSpace k (Hinge.pool a w l q₀) (fun x=> n-d*x.degree)
instance stock_finite:Module.Finite k (stock k a w l q₀ d n):=space_finite
variable {ι:Type} {pin msg:ι→k}
variable {μ:ι→ℕ}
structure MeterC (b u a w z q₀ r₀ m e δ:ℕ):Prop where
  size:b≤a
  width:u≤w
  cap:2≤z
  joint:r₀≤q₀
  high: ∃ n,m≤n∧BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n
  localFee: ∀ j≤b+u,
    amount a w z q₀ (m-e*j)≤δ+amount (a-b) (w-u) (z-2) (q₀-r₀) (m-(e+1)*j)
variable {δ:ℕ}
section
def reserveC (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (a w z q₀ d n:ℕ):Submodule k (Form k) where
  carrier:={F | F∈stock k a w z q₀ d n∧congruent pin msg μ H F}
  zero_mem':=⟨zero_mem _,fun _=> ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem':=by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
    obtain ⟨F',hf⟩:=h₁ i
    obtain ⟨G',hg⟩:=h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem':=by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
    obtain ⟨G,hg⟩:=hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _
theorem reserve_leC:reserveC pin msg μ H a w z q₀ d n≤stock k a w z q₀ d n:=
  fun _ hf=> hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ d n):=
  Submodule.finiteDimensional_of_le reserve_leC
variable [Fintype ι]
end
end Aster71.DoubleCut
end
end
end DoubleReserve
section DoublePile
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
def count (a w z q₀:ℕ):=(Hinge.pool a w z q₀).card
def shelf (k:Type) [Field k] (l a w z q₀:ℕ):=Banner.palette l (cell k a w z q₀)
def stack (k:Type) [Field k] (l a w z q₀ h:ℕ):=Banner.palette l (stock k a w z q₀ 0 h)
theorem stock_full:stock k a w z q₀ d n≤physical k a w w d n:=fun _ hf=> relax hf
theorem stack_full:stack k l a w z q₀ h≤slab k l a w h:=palette_mono le_rfl stock_full
theorem shelf_full:shelf k l a w z q₀≤rack k l a w:=
  palette_mono le_rfl (fun _ hf=> (Clipped.caps.mp (caps.mp hf).1).1)
instance finite_stack:Module.Finite k (stack k l a w z q₀ h):=
  Submodule.finiteDimensional_of_le stack_full
end Aster71.DoubleCut
end
end
end DoublePile
set_option autoImplicit false
section DoubleTangent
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
end Aster71.DoubleCut
end
end
end DoubleTangent
section DoubleDepth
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
def topImg (D:Polynomial k) (l a w z q₀ b:ℕ):=
  (stack k l a w z q₀ D.natDegree).map (testPole D b)
instance top_finite:Module.Finite k (topImg D l a w z q₀ b):=by
  unfold topImg
  infer_instance
end Aster71.DoubleCut
end
end
end DoubleDepth
section DoubleExact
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
def degree (a w z p:ℕ):= ∑ x∈Hinge.pool a w z p,x.degree
def depth (a w z p:ℕ):= ∑ x∈Hinge.pool a w z p,(x 1+x 2+x 3)
def poles (a w z p:ℕ):= ∑ x∈Hinge.pool a w z p,(x 0+1).choose 2
end Aster71.DoubleCut
end
end
end DoubleExact
end
section
set_option autoImplicit false
section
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
open Aster71.Biv
def mass (a w z:ℕ):=(Contact.entries a w z).card
def degC (a w z:ℕ):= ∑ x∈Contact.entries a w z,x.degree
def derC (a w z:ℕ):= ∑ x∈Contact.entries a w z,(x 1+x 2+x 3)
def poleC (a w z:ℕ):=poleBox a w - poleBox (a-(z+1)) (w-3*(z+1))
structure Fits (a w z:ℕ):Prop where
  tall:w≤a
  deep:3*(z+1)≤w
  proper:poleFast (a-(z+1)) (w-3*(z+1))≤poleFast a w
theorem Fits.small (h:Fits a w z):w-3*(z+1)≤a-(z+1):=by
  have:=h.tall
  omega
theorem Fits.first (h:Fits a w z):z<a:=by
  have:=h.deep
  have:=h.tall
  omega
theorem Fits.q581 (h:Fits a w z) :
    sizeBox a w=mass a w z+sizeBox (a-(z+1)) (w-3*(z+1)):=by
  simpa only [sum_const,smul_eq_mul,mul_one,Nat.sub_sub,mass,sizeBox] using
    Trim.q220 (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first
      (fun _=> (1:ℕ))
theorem Fits.deg_sum (h:Fits a w z) :
    degBox a w=degC a w z+(degBox (a-(z+1)) (w-3*(z+1)) +
      (z+1)*sizeBox (a-(z+1)) (w-3*(z+1))):=by
  rw [degBox,Trim.q220 (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first]
  simp only [Trim.q158,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,degC,degBox,sizeBox]
  ring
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
open Aster71.Biv
def massC (a w z:ℕ):=
  massFast a w - massFast (a-(z+1)) (w-3*(z+1))
def fullC (a w z:ℕ):=
  degFast a w - (degFast (a-(z+1)) (w-3*(z+1)) +
    (z+1)*massFast (a-(z+1)) (w-3*(z+1)))
theorem Fits.massC (h:Fits a w z):mass a w z=Clipped.massC a w z:=by
  rw [Clipped.massC,←q63 h.tall,←q63 h.small,h.q581,Nat.add_sub_cancel]
theorem Fits.fullC (h:Fits a w z):degC a w z=Clipped.fullC a w z:=by
  rw [Clipped.fullC,←q116 h.tall,←q116 h.small,←q63 h.small,h.deg_sum,Nat.add_sub_cancel]
theorem linear_lowerC (a w z d n:ℕ) :
    n*mass a w z≤Contact.columns a w z d n+d*degC a w z:=by
  rw [mass,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degC,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _=> by omega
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
theorem q582:physical k a w z d n≤physical k a w w d n:=
  fun _ hf=> relax hf
def store (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (D:Polynomial k)
    (π:Labels k →ₗ[k] Labels k) (l a w z d n:ℕ):=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
    (Banner.palette l (reserveC pin msg μ H a w z d n)) (LinearMap.mulLeft k (LC H)) π
theorem in_store:P∈store pin msg μ H D π l a w z d n ↔
    P∈Banner.palette l (reserveC pin msg μ H a w z d n) ∧
      ∃ S∈rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2),π P-LC H*S∈atPole D a:=by
  unfold store
  exact q235 (M:=Labels k) (atPole D a)
    (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
    (Banner.palette l (reserveC pin msg μ H a w z d n))
    (LinearMap.mulLeft k (LC H)) π P
theorem store_sub:store pin msg μ H D π l a w z d n≤archive pin msg μ H D π l a w d n:=by
  intro P hp
  obtain ⟨hP,S,hS,he⟩:=in_store.mp hp
  refine q127.mpr ⟨palette_mono le_rfl ?_ hP,S,q343 hS,he⟩
  intro F hF
  exact ⟨q582 hF.1,hF.2⟩
instance store_finite:Module.Finite k (store pin msg μ H D π l a w z d n):=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub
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
def creditC (l a w z b u n L h:ℕ):=
  (l+1)*(n*mass a w z+L*mass (a-b) (w-u) (z-2)+131071*degC (a-b) (w-u) (z-2)+
    h*derC (a-b) (w-u) (z-2))+h*poleC (a-b) (w-u) (z-2)
def debitC (l a w z b u n h δ c:ℕ):=
  (l+1)*(n*mass (a-b) (w-u) (z-2)+131071*degC a w z+h*derC a w z+262144*δ+c)+h*poleC a w z
variable [Fintype ι] [CharP k 2130706433]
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
def endWeight {B:Type} [CommSemiring B] (F:MvPolynomial Coord B):=weightedTotalDegree tag F
theorem q45 {B:Type} [CommSemiring B] (F:MvPolynomial Coord B) :
    endWeight F=F.degreeOf 3:=by
  rw [endWeight,weightedTotalDegree,degreeOf_eq_sup]
  simp only [tag_eq]
theorem q169:F∈box k a w z ↔
    F.totalDegree≤a∧Raw.index F≤w∧endWeight F≤z:=by
  rw [caps,q20,endWeight,weightedTotalDegree,Finset.sup_le_iff]
  exact and_assoc
def multipleC (H:Form k) (a w z d n:ℕ):=
  (physical k (a-H.totalDegree) (w-Raw.index H) (z-2) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z d n):=by
  unfold multipleC
  infer_instance
variable {V:Submodule k (Labels k)}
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
variable {M:Type} [AddCommGroup M] [Module E M] {ρ:Labels k→M}
  {V:Submodule k (Labels k)} {bill:ℕ→ℕ}
variable {cap:ℕ→Submodule E M} {fees bdr:ℕ→ℕ}
end Aster71.Clipped
end
end
end
section
set_option autoImplicit false
section DoubleBand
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
theorem q241 (a w z:ℕ):count a w z (w/2)=Clipped.mass a w z:=by
  rw [count,Hinge.q51,Clipped.mass]
theorem q242 (a w z:ℕ):degree a w z (w/2)=Clipped.degC a w z:=by
  rw [degree,Hinge.q51,Clipped.degC]
def agg (a w z p:ℕ) (f:Shape→ℕ):= ∑ x∈Hinge.pool a w z p,f x
theorem restore (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (ha:w≤a)
    (f:Shape→ℕ) :
    agg a w z (w/2) f=agg a w z p f +
      ∑ i∈range (w/2-p),Hinge.band a (p+1+i) (w-2*(p+1+i)) f:=by
  have h: ∀ n≤w/2-p,agg a w z (p+n) f=agg a w z p f +
      ∑ i∈range n,Hinge.band a (p+1+i) (w-2*(p+1+i)) f:=by
    intro n
    induction n with
    | zero=> simp
    | succ n ih =>
      intro hn
      have hu:=Hinge.q557 (k:=z) (P:=p+1+n) (R:=w-2*(p+1+n))
        (by omega:w=_) ha (by omega) (by constructor <;> omega) f
      rw [show p+1+n-1=p+n by omega] at hu
      rw [sum_range_succ,←Nat.add_assoc (agg a w z p f),←ih (by omega),show p+n.succ=p+1+n by omega]
      exact hu
  specialize h (w/2-p) le_rfl
  rwa [Nat.add_sub_of_le (by omega:p≤w/2)] at h
def vertex (v:ℤ→ℤ) (r:ℤ):=v r - v (r-1)
theorem q1088 (v:ℤ→ℤ) (f:ℕ→ℤ) (h₀:v (-1)=0) (h₁:v (-2)=0)
    (h: ∀ b≤n,f b=vertex v b - vertex v ((b:ℤ)-1)) :
    ∑ b∈range (n+1),f b=vertex v n:=by
  induction n with
  | zero =>
    rw [sum_range_one,h 0 le_rfl]
    simp [vertex,h₀,h₁]
  | succ n ih =>
    rw [sum_range_succ,ih (fun b hb=> h b (by omega)),h _ le_rfl,Nat.cast_succ,
      add_sub_cancel_right]
    ring
theorem strips (v:ℤ→ℤ) (h₀:v (-1)=0) (n:ℕ) :
    ∑ d∈range (n+1),vertex v (n-d:ℕ)=v n:=by
  induction n with
  | zero=> simp [vertex,h₀]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    rw [vertex,Nat.cast_succ,add_sub_cancel_right]
    ring
theorem q243 (v:ℤ→ℤ) (f:Shape→ℕ) (a p r:ℕ) (M:ℤ)
    (h₀:v (-1)=0) (h₁:v (-2)=0)
    (h: ∀ d b,d+b≤r →
      M*((∑ i∈range (a-b-p+1),f (vec i b (p-d) d)):ℕ) =
        vertex v b - vertex v ((b:ℤ)-1)) :
    M*(Hinge.band a p r f:ℤ)=v r:=by
  rw [Hinge.band,Nat.cast_sum,mul_sum,←strips v h₀ r]
  refine sum_congr rfl fun d hd=> ?_
  rw [mem_range] at hd
  rw [Nat.cast_sum,mul_sum]
  exact q1088 _ _ h₀ h₁ fun b hb=> h d b (by omega)
def removed (w p:ℕ) (g:ℤ→ℤ) (M:ℤ):=(Hinge.atEnd w p g / M).toNat
theorem q244 (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (ha:w≤a)
    (f:Shape→ℕ) (g:ℤ→ℤ) (M:ℤ) (hM:0<M)
    (h: ∀ P R:ℕ,w=2*P+R→p<P→M*(Hinge.band a P R f:ℤ)=g R-g ((R:ℤ)-2)) :
    agg a w z p f=agg a w z (w/2) f - removed w p g M:=by
  rw [restore hp hk hw ha]
  have H: ∀ n≤w/2-p,M*(∑ i∈range n,(Hinge.band a (p+1+i) (w-2*(p+1+i)) f:ℤ)) =
      g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2):=by
    intro n
    induction n with
    | zero=> simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,ih (by omega),h _ _ (by omega) (by omega),
        show ((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
        show (w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
      omega
  specialize H (w/2-p) le_rfl
  rw [show p+(w/2-p)=w/2 by omega,←Nat.cast_sum] at H
  rw [removed,Hinge.atEnd,←H,Int.mul_ediv_cancel_left _ (ne_of_gt hM),Int.toNat_natCast,
    Nat.add_sub_cancel]
end Aster71.DoubleCut
end
end
end DoubleBand
section DoubleSums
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
theorem q583 (n:ℕ) :
    2*((∑ i∈range (n+1),i:ℕ):ℤ)=(n:ℤ)*(n+1):=by
  induction n with
  | zero=> simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih]
    push_cast;ring
def faceCount (_x:Shape):ℕ:=1
def faceDegree (x:Shape):=x.degree
theorem innerCount (b d p n:ℕ) (hd:d≤p) :
    ((∑ i∈range (n+1),faceCount (vec i b (p-d) d):ℕ):ℤ)=(n:ℤ)+1:=by
  simp [faceCount]
theorem innerDegree (b d p n:ℕ) (hd:d≤p) :
    2*((∑ i∈range (n+1),faceDegree (vec i b (p-d) d):ℕ):ℤ) =
      ((n:ℤ)+1)*(n+2*(b+p)):=by
  have he (i:ℕ):faceDegree (vec i b (p-d) d)=i+(b+p):=by
    rw [faceDegree,deg_eq]
    change i+b+(p-d)+d=i+(b+p)
    omega
  simp only [he,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rw [Nat.cast_add,mul_add,q583]
  push_cast;ring
end Aster71.DoubleCut
end
end
end DoubleSums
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
def zoneCount (a p r:ℤ):=
  let q:=a-p
  16*(r+1)*(r+2)*(3*q - r+3)
def arcCount (a w r:ℤ):=
  let q:=2*a-w+2
  (r+2)*(r+4)*(4*q*r+6*q+r^2+2*r)
theorem q1093 (ha:2*p+r≤a) (hr:r≤p) :
    96*(Hinge.band a p r faceCount:ℤ)=zoneCount a p r:=by
  refine q243 (zoneCount a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneCount] <;> ring
  · simp [zoneCount] <;> ring
  intro d b hd
  rw [innerCount _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
    Nat.cast_sub (by omega:b≤a),vertex,vertex]
  unfold zoneCount
  ring
theorem q1089 (ha:2*p+r≤a) (hr:r≤p) :
    96*(Hinge.band a p r faceCount:ℤ) =
      arcCount a (2*p+r:ℕ) r - arcCount a (2*p+r:ℕ) ((r:ℤ)-2):=by
  rw [q1093 ha hr]
  push_cast
  unfold zoneCount arcCount
  ring
def fastCount (a w z p:ℕ):=
  Clipped.massC a w z - removed w p (arcCount a w) 96
theorem q1091 (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (hf:Clipped.Fits a w z) :
    count a w z p=fastCount a w z p:=by
  have he (p:ℕ):count a w z p=agg a w z p faceCount:=by
    simp [agg,faceCount,count]
  rw [he,q244 hp hk hw hf.tall faceCount (arcCount a w) 96 (by decide) ?_,
    ←he,(q241 a w z),hf.massC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have:=hf.tall
    exact q1089 (by omega) (by omega)
end Aster71.DoubleCut
end
end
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
def zoneDegree (a p r:ℤ):=
  let q:=a-p
  80*(r+1)*(r+2)*(12*p*q - 4*p*r+12*p+6*q^2+6*q - r^2+r)
def arcDegree (a w r:ℤ):=
  let q:=2*a-w+2
  (r+2)*(r+4)*(20*q^2*r+30*q^2+40*q*r*w - 40*q*r+60*q*w - 60*q - 4*r^3+10*r^2*w - 31*r^2+20*r*w - 42*r)
theorem q1094 (ha:2*p+r≤a) (hr:r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ)=zoneDegree a p r:=by
  refine q243 (zoneDegree a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneDegree] <;> ring
  · simp [zoneDegree] <;> ring
  intro d b hd
  rw [show (1920:ℤ)=960*2 by rfl,mul_assoc,innerDegree _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
    Nat.cast_sub (by omega:b≤a),vertex,vertex]
  unfold zoneDegree
  ring
theorem q1090 (ha:2*p+r≤a) (hr:r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ) =
      arcDegree a (2*p+r:ℕ) r - arcDegree a (2*p+r:ℕ) ((r:ℤ)-2):=by
  rw [q1094 ha hr]
  push_cast
  unfold zoneDegree arcDegree
  ring
def fastDegree (a w z p:ℕ):=
  Clipped.fullC a w z - removed w p (arcDegree a w) 1920
theorem q1092 (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (hf:Clipped.Fits a w z) :
    degree a w z p=fastDegree a w z p:=by
  have he (p:ℕ):degree a w z p=agg a w z p faceDegree:=by
    rfl
  rw [he,q244 hp hk hw hf.tall faceDegree (arcDegree a w) 1920 (by decide) ?_,
    ←he,(q242 a w z),hf.fullC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have:=hf.tall
    exact q1090 (by omega) (by omega)
end Aster71.DoubleCut
end
end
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
end Aster71.DoubleCut
end
end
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
end Aster71.DoubleCut
end
end
end
section
set_option autoImplicit false
section BevelLedger
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Biv Banner
variable {Y₀:ℕ}
theorem q168 (hp:w≤2*p+1) (hz:w≤z) (a:ℕ) :
    Hinge.pool a w z p=Contact.entries a w w:=by
  rw [q69 hp,q342 hz]
inductive Model (a w z p:ℕ):Prop
  | plain (ha:w≤a) (hp:w≤2*p+1) (hz:w≤z)
  | cropped (hp:w≤2*p+1) (hf:Clipped.Fits a w z)
  | both (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (hf:Clipped.Fits a w z)
def baseCount (a w z p:ℕ):=
  if w≤2*p+1 then
    if w≤z then massFast a w else Clipped.massC a w z
  else DoubleCut.fastCount a w z p
theorem q1086 (h:Model a w z p):baseCount a w z p=DoubleCut.count a w z p:=by
  unfold baseCount
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.count,q168 hp hz,←q63 ha];rfl
  | cropped hp hf =>
    have:=hf.deep
    rw [if_pos hp,if_neg (by omega: ¬w≤z),←hf.massC,←DoubleCut.q241,
      DoubleCut.count,DoubleCut.count,Hinge.q51,q69 hp]
  | both hp hk hw hf =>
    by_cases he:w≤2*p+1
    · have:p=w/2:=by omega
      subst p
      have:=hf.deep
      rw [if_pos he,if_neg (by omega: ¬w≤z),DoubleCut.q241,hf.massC]
    rw [if_neg he,DoubleCut.q1091 hp hk hw hf]
def baseDegree (a w z p:ℕ):=
  if w≤2*p+1 then
    if w≤z then degFast a w else Clipped.fullC a w z
  else DoubleCut.fastDegree a w z p
theorem q1087 (h:Model a w z p):baseDegree a w z p=DoubleCut.degree a w z p:=by
  unfold baseDegree
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.degree,q168 hp hz,←q116 ha];rfl
  | cropped hp hf =>
    have:=hf.deep
    rw [if_pos hp,if_neg (by omega: ¬w≤z),←hf.fullC,←DoubleCut.q242,
      DoubleCut.degree,DoubleCut.degree,Hinge.q51,q69 hp]
  | both hp hk hw hf =>
    by_cases he:w≤2*p+1
    · have:p=w/2:=by omega
      subst p
      have:=hf.deep
      rw [if_pos he,if_neg (by omega: ¬w≤z),DoubleCut.q242,hf.fullC]
    rw [if_neg he,DoubleCut.q1092 hp hk hw hf]
end Aster71.Bevel
end
end
end BevelLedger
section BevelActual
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {Y₀:ℕ}
theorem q240 (a w z p L:ℕ) :
    tiles a w z p L=tiles a w z p (a+w-(a+w-L)):=by
  ext x
  rw [tile,tile,ord_eq]
  omega
theorem q239 (x:Shape):x.degree-(x 1+x 2+x 3)=x 0:=by
  rw [deg_eq]
  omega
def valueCount (a w z p L:ℕ):=
  baseCount a w z p - fastRows a w (a+w-L) 1 0 0 0
theorem valueCount_eq (hf:Fit a w z p (a+w-L)) (hm:Model a w z p) :
    valueCount a w z p L=count a w z p L:=by
  have he:=loss_eq hf (item 1 0 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,q239,sum_const,smul_eq_mul,mul_one] at he
  rw [valueCount,q1086 hm,q231 hf.tall hf.narrow,DoubleCut.count,count,q240 a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 1 0 0 0)
  omega
def valueDegree (a w z p L:ℕ):=
  baseDegree a w z p - fastRows a w (a+w-L) 0 1 0 0
theorem valueDegree_eq (hf:Fit a w z p (a+w-L)) (hm:Model a w z p) :
    valueDegree a w z p L=degree a w z p L:=by
  have he:=loss_eq hf (item 0 1 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,q239,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDegree,q1087 hm,q231 hf.tall hf.narrow,DoubleCut.degree,degree,q240 a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 1 0 0)
  omega
end Aster71.Bevel
end
end
end BevelActual
end
section
set_option autoImplicit false
section BevelStore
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
def store (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (D:Polynomial k)
    (π:Labels k →ₗ[k] Labels k) (l a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ):=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π
theorem in_store:P∈store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ↔
    P∈Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n) ∧
      ∃ S∈shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁),π P-LC H*S∈atPole D a:=by
  unfold store
  exact q235 (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n))
    (LinearMap.mulLeft k (LC H)) π P
theorem store_sub:store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n≤archive pin msg μ H D π l a w d n:=by
  intro P hp
  obtain ⟨hP,S,hS,he⟩:=in_store.mp hp
  refine q127.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩
instance store_finite:Module.Finite k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n):=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub
end Aster71.Bevel
end
end
end BevelStore
section BevelCash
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
def creditC (l a w z q₀ L₀ t₀ r₀ L₁ b u n L h:ℕ):=
  (l+1)*(n*count a w z q₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
    h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)
def debitC (l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c:ℕ):=
  (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree a w z q₀ L₀+h*depth a w z q₀ L₀+262144*δ+c)+h*poles a w z q₀ L₀
variable [Fintype ι] [CharP k 2130706433]
end Aster71.Bevel
end
end
end BevelCash
end
