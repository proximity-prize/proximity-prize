import ProximityPrize.SubmissionLower.FastScalar19
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {P:Polynomial k}
theorem q345 (hp:P.natDegree≤d) (F:Form k) :
    (eval (state P) F).natDegree≤altitude d F:=by
  conv=> lhs;rw [F.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  rw [eval_monomial,Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (ceiling d F x hx))
  refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
  rw [Finsupp.degree_eq_sum,mul_sum]
  have hh (i:Coord):=Polynomial.natDegree_pow_le_of_le (x i) (q233 hp i)
  refine (sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
    (sum_le_sum fun i _=> ?_)
  simpa only [mul_comm] using hh i
theorem q166 (i:Coord) (hF:pderiv i F≠0) (d:ℕ) :
    altitude d (pderiv i F)+d≤altitude d F:=by
  have hh (x:Shape) (hx:x∈(pderiv i F).support) :
      ((pderiv i F).coeff x).natDegree+d*x.degree+d≤altitude d F:=by
    have he:=mem_support_iff.mp hx
    rw [coeff_pderiv] at he ⊢
    have hf:=ceiling d F _ (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree,Finsupp.degree_single,mul_add,mul_one,←add_assoc] at hf
    refine (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _).trans hf
    have hx':((x i:Polynomial k)+1).natDegree=0:=by
      rw [←map_natCast (Polynomial.C (R:=k)),←map_one (Polynomial.C (R:=k)),←map_add]
      exact Polynomial.natDegree_C _
    exact Polynomial.natDegree_mul_le.trans (by rw [hx',add_zero])
  obtain ⟨x,hx⟩:=support_nonempty.mpr hF
  have hd:d≤altitude d F:=(Nat.le_add_left ..).trans (hh _ hx)
  apply (Nat.le_sub_iff_add_le hd).mp
  exact altitude_iff.mpr fun x hx=> (Nat.le_sub_iff_add_le hd).mpr (hh _ hx)
theorem q578 (P:Polynomial k) (F:Form k) :
    eval (point E P) (toE F)=ν (eval (state P) F):=by
  induction F using MvPolynomial.induction_on with
  | C p=> rw [map_C,eval_C,eval_C]
  | add F G hf hg=> simp only [map_add,hf,hg]
  | mul_X F i hf=> rw [map_mul,map_mul,hf,map_X,eval_X,map_mul,map_mul,eval_X];rfl
theorem q167 :
    eval (point E P) (toE F)=0↔eval (state P) F=0:=by
  rw [q578,map_eq_zero_iff ν (IsFractionRing.injective ..)]
theorem q346 [CharP k 2130706433] (hp:P.eval α=β)
    (hh:lineX α^m∣tube α β F):localX α^m∣eval (state P) F:=by
  have ht:=q229 α P
  rw [hp] at ht
  exact moves.passes (RingHom.id (Polynomial k)) ht hh
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {P:Polynomial k} {μ:ι→ℕ}
theorem q128 (hi:Function.Injective pin) (hn:P≠0)
    (hh: ∀ i∈J,localX (pin i)^(μ i)∣P) :
    ∑ i∈J,μ i≤P.natDegree:=by
  have hd: ∏ i∈J,localX (pin i)^(μ i)∣P:=by
    refine prod_dvd_of_coprime ?_ hh
    exact fun _ _ _ _ he=> (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right
  have ht:=Polynomial.natDegree_le_of_dvd hd hn
  rw [Polynomial.natDegree_prod_of_monic _ _
    (fun i _=> (Polynomial.monic_X_sub_C _).pow _)] at ht
  simpa only [localX,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using ht
theorem q347 (J:Finset ι) (μ:ι→ℕ) (e m:ℕ) :
    m*J.card≤(∑ i∈J,(m-e*μ i))+e*∑ i∈J,μ i:=by
  rw [mul_sum,←sum_add_distrib,mul_comm m,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _=> by omega
theorem q580 (J:Finset ι) (μ:ι→ℕ) :
    ∑ i∈J,μ i≤(∑ i∈J,(μ i-1))+J.card:=by
  have ht:J.card= ∑ _∈J,(1:ℕ):=by simp
  rw [ht,←sum_add_distrib]
  exact sum_le_sum fun i _=> by omega
variable [CharP k 2130706433]
theorem q579 (hi:Function.Injective pin)
    (hp:P.natDegree≤d) (hits: ∀ i∈J,P.eval (pin i)=msg i)
    (hh: ∀ i,Precision (pin i) (msg i) H (μ i))
    (hs:eval (state P) (pderiv 3 H)≠0) :
    (∑ i∈J,μ i)+d≤altitude d H+J.card:=by
  have hn:pderiv 3 H≠0:=fun he=> hs (by rw [he,map_zero])
  have ht:=q128 (J:=J) (μ:=fun i=> μ i-1) hi hs
    (fun i h=> q346 (hits i h) (q163 (hh i).divides))
  have he:=(Nat.add_le_add_right (ht.trans (q345 hp _)) d).trans (q166 3 hn d)
  have hh':=q580 J μ
  omega
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def multiple (H:Form k) (a w d n:ℕ):=
  (physical k (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finite:Module.Finite k (multiple H a w d n):=by
  unfold multiple
  infer_instance
theorem multiple_dim (H:Form k) (a w d n:ℕ) :
    finrank k (multiple H a w d n) ≤
      columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d (n-altitude d H):=by
  rw [←q49 k]
  exact Submodule.finrank_map_le ..
theorem factor_physical (hF:F∈physical k a w w d n) (hd:H∣F) :
    F∈multiple H a w d n:=by
  by_cases h₀:F=0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩:=support_nonempty.mpr h₀
  have hn:=(Nat.zero_le _).trans_lt (q10.mp hF _ hx).2
  obtain ⟨G,rfl⟩:=hd
  obtain ⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩:=(q28 hn).mp hF
  rw [q20,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  refine ⟨G,(q28 (by omega)).mpr ⟨q20.mpr ⟨by omega,by omega⟩,by omega⟩,rfl⟩
variable {ι:Type} [Fintype ι] {pin msg:ι→k} {r₀:ι→ℕ}
theorem q577 {δ:ℕ} (h₁: ∀ i,finrank k ((physical k a w w d n).map
    (modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))≤δ)
    (h₂:Fintype.card ι*δ+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      d (n-altitude d H)< columns a w w d n) :
    ∃ F∈physical k a w w d n,¬H∣F∧∀ i,∃ G,lineX (pin i)^(r₀ i) ∣
      tube (pin i) (msg i) (F-H*G):=by
  by_contra! h
  let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  have he: ∀ F∈physical k a w w d n,(∀ i,f i F=0)→F∈multiple H a w d n:=by
    intro F hF hh
    apply factor_physical hF
    by_contra hn
    obtain ⟨i,hi⟩:=h F hF hn
    obtain ⟨G,_,hg⟩:=modTest_zero.mp (hh i)
    exact hi G hg
  let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  let _: ∀ i,AddCommGroup (T i):=fun i=> by unfold T;infer_instance
  let _: ∀ i,Module k (T i):=fun i=> by unfold T;infer_instance
  have ht:=simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
    (P:=T) f he
  rw [q49] at ht
  apply h₂.not_ge
  refine ht.trans (Nat.add_le_add ?_ (multiple_dim ..))
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _=> h₁ i
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {P:Polynomial k} {μ:ι→ℕ}
def congruent (pin msg:ι→k) (μ:ι→ℕ) (H F:Form k):=
  ∀ i,∃ G,lineX (pin i)^(μ i)∣tube (pin i) (msg i) (F-H*G)
def limitAt (d L m e:ℕ):=m*178305-e*(L+178305-d)
variable [CharP k 2130706433]
theorem q344 (hi:Function.Injective pin) (hp:P.natDegree≤d)
    (hits: ∀ i∈J,P.eval (pin i)=msg i)
    (hF:congruent pin msg μ H F) (hz:eval (state P) H=0)
    (ht:altitude d F< ∑ i∈J,μ i) :
    eval (state P) F=0:=by
  by_contra he
  refine ht.not_ge ((q128 hi he ?_).trans (q345 hp F))
  intro i hi
  obtain ⟨G,hG⟩:=hF i
  have hh:=q346 (hits i hi) hG
  rwa [map_sub,map_mul,hz,zero_mul,sub_zero] at hh
theorem q238 (hi:Function.Injective pin) (hp:P.natDegree≤d)
    (hits: ∀ i∈J,P.eval (pin i)=msg i) (hc:J.card=178305)
    (hh: ∀ i,Precision (pin i) (msg i) H (μ i))
    (hF:congruent pin msg (fun i=> m-e*μ i) H F)
    (hz:eval (state P) H=0) (hs:eval (state P) (pderiv 3 H)≠0)
    (ht:altitude d F< limitAt d (altitude d H) m e) :
    eval (state P) F=0:=by
  have he:=q579 hi hp hits hh hs
  rw [hc] at he
  have hw:=Nat.mul_le_mul_left e
    (show ∑ i∈J,μ i≤altitude d H+178305-d by omega)
  have hx:=q347 J μ e m
  rw [hc] at hx
  apply q344 hi hp hits hF hz
  unfold limitAt at ht
  omega
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {ι:Type} {pin msg:ι→k}
structure Meter (b u a w m e δ:ℕ):Prop where
  size:b≤a
  width:u≤w
  high: ∃ n,m≤n∧Balanced (a-b) (w-u) n
  localFee: ∀ j≤b+u,
    cost a w w (m-e*j)≤δ+cost (a-b) (w-u) (w-u) (m-(e+1)*j)
def Gain (d L b u a w m e δ:ℕ):=
  let n:=limitAt d L m e
  262144*δ+columns (a-b) (w-u) (w-u) d (n-L)< columns a w w d n
variable {δ:ℕ} [CharP k 2130706433]
theorem Meter.fee (h:Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH:Atom R H) (hp:Precision α β H j) (d n:ℕ) :
    finrank k ((physical k a w w d n).map
      (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j)))≤δ:=by
  obtain ⟨t,ht,hb⟩:=h.high
  have hh:=modTest_bound (H:=H) (q20.mpr ⟨le_rfl,le_rfl⟩)
    h.size h.width hp hb (show m-e*j-j≤t by omega)
    (physical k a w w d n) phys_le
  have hl:=h.localFee j (contact_bound hH hp.divides)
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)
theorem Meter.pick [Fintype ι] {μ:ι→ℕ} (h:Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH:Atom R H) (hp: ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc:Fintype.card ι=262144)
    (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    ∃ F∈physical k a w w d (limitAt d (altitude d H) m e),
      ¬H∣F∧congruent pin msg (fun i=> m-e*μ i) H F:=
  q577 (r₀:=fun i=> m-e*μ i) (fun i=> h.fee hH (hp i) _ _) (by rw [hc];exact hg)
end Aster71.Contact
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {ι:Type} {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
def reserve (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (a w d n:ℕ):Submodule k (Form k) where
  carrier:={F | F∈physical k a w w d n∧congruent pin msg μ H F}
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
theorem q341:reserve pin msg μ H a w d n≤physical k a w w d n:=
  fun _ hf=> hf.1
instance finite_reserve:Module.Finite k (reserve pin msg μ H a w d n):=
  Submodule.finiteDimensional_of_le q341
variable [Fintype ι]
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {M:Type} [AddCommGroup M] [Module k M]
def curtail (U W S:Submodule k M) (g f:M →ₗ[k] M):=
  S ⊓ LinearMap.ker ((contraction U W g).comp f)
theorem q235 (U W S:Submodule k M) (g f:M →ₗ[k] M) (x:M) :
    x∈curtail U W S g f↔x∈S∧∃ y∈W,f x-g y∈U:=by
  rw [curtail,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.comp_apply,q561]
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {ι:Type} {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
def archive (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (D:Polynomial k)
    (π:Labels k →ₗ[k] Labels k) (l a w d n:ℕ):=
  curtail (k:=k) (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
    (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π
theorem q127:P∈archive pin msg μ H D π l a w d n ↔
    P∈palette l (reserve pin msg μ H a w d n) ∧
      ∃ Q∈rack k l (a-H.totalDegree) (w-Raw.index H),π P-LC H*Q∈atPole D a:=by
  unfold archive
  exact q235 (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
    (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π P
theorem q234:archive pin msg μ H D π l a w d n≤physically k l a w d n:=
  fun _ hp=> palette_mono le_rfl q341 (q127.mp hp).1
instance finite_archive:Module.Finite k (archive pin msg μ H D π l a w d n):=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) q234
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Biv
def credit (l a w b u n L h:ℕ):=
  (l+1)*(n*sizeBox a w+L*sizeBox (a-b) (w-u)+131071*degBox (a-b) (w-u)+
    h*derBox (a-b) (w-u))+h*poleBox (a-b) (w-u)
def debit (l a w b u n h δ c:ℕ):=
  (l+1)*(n*sizeBox (a-b) (w-u)+131071*degBox a w+h*derBox a w+262144*δ+c)+h*poleBox a w
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {ι:Type} {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
open Raw
variable [Fintype ι] [CharP k 2130706433]
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem q1082 (D:Polynomial k) (hF:F∈physical k a w w d n)
    (hd:n=0∨D.natDegree+n≤m):cc D*F∈physical k a w w d m:=by
  refine q10.mpr fun x hx=> ?_
  have h:=MvPolynomial.mem_support_iff.mp hx
  rw [MvPolynomial.coeff_C_mul] at h
  obtain ⟨hb,hh⟩:=q10.mp hF x (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h))
  refine ⟨hb,?_⟩
  rw [MvPolynomial.coeff_C_mul]
  have:=Polynomial.natDegree_mul_le (p:=D) (q:=F.coeff x)
  omega
theorem q1083 (D:Polynomial k) (hP:P∈physically k l a w d n)
    (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈physically k l a w d m:=by
  obtain ⟨h₁,h₂⟩:=q8.mp hP
  refine q8.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans h₁,fun i=> ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact q1082 _ (h₂ i) hd
def ceiling (H:Form k) (l a w d n:ℕ):Submodule k (Labels k):=
  physically k l a w d n ⊔ (Ideal.span {LC H}).restrictScalars k
theorem q165:P∈ceiling H l a w d n ↔
    ∃ Q∈physically k l a w d n,LC H∣P-Q:=by
  rw [ceiling,Submodule.mem_sup]
  constructor
  · rintro ⟨Q,hQ,R,hR,rfl⟩
    exact ⟨Q,hQ,by rw [add_sub_cancel_left Q R];exact Ideal.mem_span_singleton.mp hR⟩
  rintro ⟨Q,hQ,h⟩
  exact ⟨Q,hQ,P-Q,Ideal.mem_span_singleton.mpr h,add_sub_cancel Q P⟩
theorem q236 (D:Polynomial k) (hP:P∈ceiling H l a w d n)
    (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈ceiling H l a w d m:=by
  obtain ⟨Q,hQ,h⟩:=q165.mp hP
  refine q165.mpr ⟨_,q1083 D hQ hd,?_⟩
  rw [←mul_sub (LC (cc D)) P Q]
  exact dvd_mul_of_dvd_right h _
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {A B:Polynomial k}
def retain (H:Form k) (l a w d n r:ℕ):Submodule k (Labels k) where
  carrier:={P | ∃ A:Polynomial k,A≠0∧LC (cc A)*P∈ceiling H l a w d (A.natDegree+n-r)}
  zero_mem':=⟨1,one_ne_zero,by rw [mul_zero];exact zero_mem _⟩
  add_mem':=by
    rintro P Q ⟨A,hA,hP⟩ ⟨B,hB,hQ⟩
    refine ⟨A*B,mul_ne_zero hA hB,?_⟩
    rw [Polynomial.natDegree_mul hA hB,map_mul,map_mul,mul_add,
      mul_comm (LC (cc A)) (LC (cc B)),mul_assoc,mul_comm (LC (cc B)) (LC (cc A)),mul_assoc]
    exact Submodule.add_mem _ (q236 B hP (by omega)) (q236 A hQ (by omega))
  smul_mem':=by
    rintro c P ⟨A,hA,hP⟩
    refine ⟨A,hA,?_⟩
    rw [mul_smul_comm c (LC (cc A)) P]
    exact Submodule.smul_mem _ _ hP
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {A:Polynomial k}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {ι:Type} [Fintype ι] {p₀:ι→Labels k}
variable {M:Type} [AddCommGroup M] [Module E M] {z:ι→M}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {M:Type} [AddCommGroup M] [Module k M]
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M:Type} [AddCommGroup M] [Module E M] {z:Labels k→M}
  {V:Submodule k (Labels k)} {bill:ℕ→ℕ}
def layer (V:Submodule k (Labels k)) (H:Form k) (l a w d n r:ℕ):=
  V ⊓ retain H l a w d n r
instance layer_finite [Module.Finite k V]:Module.Finite k (layer V H l a w d n r):=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k)
    (inf_le_left:layer V H l a w d n r≤V)
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M:Type} [AddCommGroup M] [Module E M] {z:Labels k→M}
  {V:Submodule k (Labels k)} {bill:ℕ→ℕ}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {E M:Type} [Field E] [AddCommGroup M] [Module E M]
  {U V W:Submodule E M} {cap:ℕ→Submodule E M} {μ bdr:ℕ→ℕ}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M:Type} [AddCommGroup M] [Module E M] {z:Labels k→M}
  {V:Submodule k (Labels k)} {bill:ℕ→ℕ}
variable {cap:ℕ→Submodule E M} {μ bdr:ℕ→ℕ}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M:Type} [AddCommGroup M] [Module E M] {z:Labels k→M}
  {V:Submodule k (Labels k)} {bill:ℕ→ℕ}
variable {cap:ℕ→Submodule E M} {μ bdr:ℕ→ℕ}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def scale (i:Coord):=if 2≤ i.val then i.val else 0
def tail (x:Shape):=Finsupp.weight scale x
def strip (a w r:ℕ):=(Contact.entries a w w).filter (fun x=> tail x<r)
def tailBox (E:Type) [Field E] (a w r:ℕ):=
  restrictSupport E (↑(strip a w r):Set Shape)
instance tail_finite_space:Module.Finite E (tailBox E a w r):=
  Module.Finite.of_basis (basisRestrictSupport E _)
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def tailView (φ:MvPolynomial Coord E →ₐ[E] L) (a w r:ℕ):=
  (tailBox E a w r).map φ.toLinearMap
instance view_finite:Module.Finite E (tailView φ a w r):=by
  unfold tailView
  infer_instance
end Aster71.Banner
end
end
end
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
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {ι:Type} {pin msg:ι→k}
variable {μ:ι→ℕ}
structure MeterC (b u a w z m e δ:ℕ):Prop where
  size:b≤a
  width:u≤w
  cap:2≤z
  high: ∃ n,m≤n∧BalancedC (a-b) (w-u) (z-2) n
  localFee: ∀ j≤b+u,
    cost a w z (m-e*j)≤δ+cost (a-b) (w-u) (z-2) (m-(e+1)*j)
variable {δ:ℕ}
section
def reserveC (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (a w z d n:ℕ):Submodule k (Form k) where
  carrier:={F | F∈physical k a w z d n∧congruent pin msg μ H F}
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
theorem reserve_leC:reserveC pin msg μ H a w z d n≤physical k a w z d n:=
  fun _ hf=> hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z d n):=
  Submodule.finiteDimensional_of_le reserve_leC
variable [Fintype ι]
end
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
def rackC (k:Type) [Field k] (l a w z:ℕ):=Banner.palette l (box k a w z)
theorem q343:rackC k l a w z≤rack k l a w:=
  palette_mono le_rfl (fun _ h=> (caps.mp h).1)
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
open Aster71.Trim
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
end Aster71.Clipped
end
end
end
section
set_option autoImplicit false
section BevelShadow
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
def shadowC (H:Form k) (α β:k) (a w z q₀ L₀ m:ℕ):Submodule k (Image α m):=
  (frame k a w z q₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTestC (H:Form k) (α β:k) (a w z q₀ L₀ m:ℕ):=
  (shadowC H α β a w z q₀ L₀ m).mkQ.comp (channel α β m)
theorem shadow_leC (hb:H∈frame k b u t₀ r₀ L₁) (ha:b≤a) (hw:u≤w) (hz:t₀≤z) (hr:r₀≤q₀) (hL:L₁≤L₀) :
    shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m≤area α β a w z q₀ L₀ m:=by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg:=product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg
theorem modTest_zeroC:modTestC H α β a w z q₀ L₀ m F=0 ↔
    ∃ G∈frame k a w z q₀ L₀,lineX α^m∣tube α β (F-H*G):=by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←q17,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←q17,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩
theorem shadow_dimC (hp:Precision α β H j) (a w z q₀ L₀ m:ℕ) :
    finrank k (shadowC H α β a w z q₀ L₀ m)=finrank k (area α β a w z q₀ L₀ (m-j)):=by
  apply q67
  intro F
  change channel α β m (H*F)=0↔channel α β (m-j) F=0
  rw [q17,q17,hp.cancel]
theorem modTest_boundC [CharP k 2130706433] (hb:H∈frame k b u t₀ r₀ L₁) (ha:b≤a)
    (hw:u≤w) (hz:t₀≤z) (hr:r₀≤q₀) (hL:L₁≤L₀) (hp:Precision α β H j) (hB:DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n) (hm:m-j≤n)
    (P:Submodule k (Form k)) (hP:P≤frame k a w z q₀ L₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m))+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
      ≤bill a w z q₀ L₀ m:=by
  let f:=channel α β m
  let V:=shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
  have hl:V≤(frame k a w z q₀ L₀).map f:=shadow_leC hb ha hw hz hr hL
  have h₁:Module.Finite k ((frame k a w z q₀ L₀).map f):=area_finite
  have hg:=q121 _ f _ hl
  rw [show finrank k V=bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
    (shadow_dimC hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
  have h₂:Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)):=by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f))+_≤_
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)
end Aster71.Bevel
end
end
end BevelShadow
section BevelReserve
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
def volume (a w z q₀ L₀ d n:ℕ):=
  ∑ x∈tiles a w z q₀ L₀,(n-d*x.degree)
def stock (k:Type) [Field k] (a w l q₀ L₀ d n:ℕ):=
  seriesSpace k (tiles a w l q₀ L₀) (fun x=> n-d*x.degree)
instance stock_finite:Module.Finite k (stock k a w l q₀ L₀ d n):=space_finite
theorem stock_dim (k:Type) [Field k] (a w l q₀ L₀ d n:ℕ) :
    finrank k (stock k a w l q₀ L₀ d n)=volume a w l q₀ L₀ d n:=q34 ..
theorem stock_mem:F∈stock k a w l q₀ L₀ d n ↔
    ∀ x∈F.support,x∈tiles a w l q₀ L₀∧(F.coeff x).natDegree+d*x.degree< n:=by
  rw [stock,q13]
  exact forall_congr' fun x=> forall_congr' fun _=> and_congr_right' (by omega)
theorem stock_le:stock k a w l q₀ L₀ d n≤frame k a w l q₀ L₀:=
  fun _ hF=> member.mpr fun x hx=> (stock_mem.mp hF x hx).1
theorem stock_iff (hn:0<n) :
    F∈stock k a w z q₀ L₀ d n↔F∈frame k a w z q₀ L₀∧altitude d F< n:=by
  constructor
  · intro h
    refine ⟨stock_le h,?_⟩
    have he:altitude d F≤n-1:=by
      refine altitude_iff.mpr fun x hx=> ?_
      have:=(stock_mem.mp h x hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact stock_mem.mpr fun x hx=> ⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩
variable {ι:Type} {pin msg:ι→k}
variable {μ:ι→ℕ}
structure MeterC (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ:ℕ):Prop where
  size:b≤a
  width:u≤w
  cap:t₀≤z
  joint:r₀≤q₀
  sloped:L₁≤L₀
  high: ∃ n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
  localFee: ∀ j≤b+u,∃ U,L₀≤U ∧
    bill a w z q₀ U (m-e*j)≤δ+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)
variable {δ:ℕ}
section
def reserveC (pin msg:ι→k) (μ:ι→ℕ) (H:Form k) (a w z q₀ L₀ d n:ℕ):Submodule k (Form k) where
  carrier:={F | F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F}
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
theorem in_reserveC:F∈reserveC pin msg μ H a w z q₀ L₀ d n ↔
    F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_leC:reserveC pin msg μ H a w z q₀ L₀ d n≤stock k a w z q₀ L₀ d n:=
  fun _ hf=> hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ L₀ d n):=
  Submodule.finiteDimensional_of_le reserve_leC
variable [Fintype ι]
end
end Aster71.Bevel
end
end
end BevelReserve
end
section
set_option autoImplicit false
section BevelPile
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
def count (a w z q₀ L₀:ℕ):=(tiles a w z q₀ L₀).card
def shelf (k:Type) [Field k] (l a w z q₀ L₀:ℕ):=Banner.palette l (frame k a w z q₀ L₀)
def stack (k:Type) [Field k] (l a w z q₀ L₀ h:ℕ):=Banner.palette l (stock k a w z q₀ L₀ 0 h)
theorem stock_full:stock k a w z q₀ L₀ d n≤physical k a w w d n:=by
  intro F hf
  refine DoubleCut.relax (q₀:=q₀) (z:=z) (q13.mpr fun x hx=> ⟨?_,(q13.mp hf x hx).2⟩)
  exact (mem_filter.mp (q13.mp hf x hx).1).1
theorem stack_full:stack k l a w z q₀ L₀ h≤slab k l a w h:=palette_mono le_rfl stock_full
theorem shelf_full:shelf k l a w z q₀ L₀≤rack k l a w:=
  palette_mono le_rfl (fun _ hf=> (Clipped.caps.mp (DoubleCut.caps.mp (caps.mp hf).1).1).1)
instance finite_stack:Module.Finite k (stack k l a w z q₀ L₀ h):=
  Submodule.finiteDimensional_of_le stack_full
end Aster71.Bevel
end
end
end BevelPile
section BevelTangent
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
end Aster71.Bevel
end
end
end BevelTangent
section BevelDepth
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
def topImg (D:Polynomial k) (l a w z q₀ L₀ b:ℕ):=
  (stack k l a w z q₀ L₀ D.natDegree).map (testPole D b)
instance top_finite:Module.Finite k (topImg D l a w z q₀ L₀ b):=by
  unfold topImg
  infer_instance
end Aster71.Bevel
end
end
end BevelDepth
section BevelExact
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
def degree (a w z p L₀:ℕ):= ∑ x∈tiles a w z p L₀,x.degree
def depth (a w z p L₀:ℕ):= ∑ x∈tiles a w z p L₀,(x 1+x 2+x 3)
def poles (a w z p L₀:ℕ):= ∑ x∈tiles a w z p L₀,(x 0+1).choose 2
end Aster71.Bevel
end
end
end BevelExact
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
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def bulk (a w z p m:ℕ):= ∑ x∈Hinge.pool a w z p,Hinge.charge w z p m x
theorem q69 (hp:w≤2*p+1) (a z:ℕ):Hinge.pool a w z p=Contact.entries a w z:=by
  ext x
  rw [Hinge.inside,entry,ord_eq]
  omega
theorem q237 (hp:w≤2*p+1) (a z m:ℕ):bulk a w z p m=cost a w z m:=by
  rw [bulk,q69 hp,cost]
  refine sum_congr rfl fun x hx=> ?_
  have hw:=(entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
  rw [Hinge.saturation (by omega:w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]
theorem q342 (hz:w≤z) (a:ℕ):Contact.entries a w z=Contact.entries a w w:=by
  ext x
  rw [entry,entry,ord_eq]
  omega
theorem q1085 (hz:w≤z) (hw:b+2*c+3*d≤w) (a:ℕ) :
    Tickets.saved w z a b c d=Tickets.saved w w a b c d:=by
  apply le_antisymm
  · rw [Tickets.unbounded hw,Tickets.saved]
    apply Nat.add_le_add_left
    exact le_min (le_trans (min_le_left ..) (min_le_left ..))
      (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
        (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_left ..))))
          (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
  · unfold Tickets.saved Tickets.gain Tickets.limit
    gcongr
theorem full_bulk (hp:w≤2*p+1) (hz:w≤z) (a m:ℕ) :
    bulk a w z p m=cost a w w m:=by
  rw [q237 hp,cost,q342 hz,cost]
  refine sum_congr rfl fun x hx=> ?_
  have hw:=(entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Contact.loss Tickets.fee
  rw [q1085 hz hw]
theorem q1084 (hp:w≤2*p+1) (h:Clipped.BalancedC a w z n) :
    DoubleCut.BalancedC a w z p n:=by
  refine ⟨h.1,?_⟩
  change bulk a w z p n≤_
  rw [q237 hp,Hinge.space,q69 hp]
  exact h.2
theorem full_balance (hp:w≤2*p+1) (hz:w≤z) (h:Balanced a w n) :
    DoubleCut.BalancedC a w z p n:=by
  refine ⟨h.1,?_⟩
  change bulk a w z p n≤_
  rw [full_bulk hp hz,Hinge.space,q69 hp,q342 hz]
  exact h.2
end Aster71.Bevel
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
end Aster71.DoubleCut
end
end
end
