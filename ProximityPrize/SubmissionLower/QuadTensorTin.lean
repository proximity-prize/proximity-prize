import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadTensorPair
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
section
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
section
variable {β H : Four k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
section
abbrev SplitIdx (D B L a : ℕ) := Col D B L ⊕ Stripe a B L

def branch (P H : Four k) (f : SplitIdx D B L a → Polynomial k) : Poly k :=
  embed k H * pack (fun i => f (.inl i)) + embed k P * sheet (fun i => f (.inr i))

def stitch (β : Four k) (f : SplitIdx D B L a → Polynomial k) : Poly k :=
  pack (fun i => f (.inl i)) + embed k β * «X» 1 * sheet (fun i => f (.inr i))

theorem branch_size (h : Pure Q β H N a) (hp : Shape P Q a)
    (hd : B+a+1 ≤ D) (f : SplitIdx D B L a → Polynomial k) :
    limited (D+a) B L (branch P H f) := by
  have ht := embed_height h.deg.le h.left.le h.right.le
  apply plus
  · exact extend (times ht (pack_support _)) (by omega) (by omega) (by omega)
  intro u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have := hp.left _ hv
  have := sheet_support _ hw
  simp only [Finsupp.add_apply]
  omega

theorem stitch_size (h : Pure Q β H N a)
    (hd : B+a+1 ≤ D) (f : SplitIdx D B L a → Polynomial k) :
    limited D (B+1) L (stitch β f) := by
  have ht := times (embed_height h.zero.le h.narrow.1 h.narrow.2) speed
  apply plus
  · exact extend (pack_support _) le_rfl (by omega) le_rfl
  intro u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have := ht _ hv
  have := sheet_support _ hw
  simp only [Finsupp.add_apply]
  omega

theorem stitch_eval (h : Pure Q β H N a) (hp : Chart Γ g S T P Q a)
    (f : SplitIdx D B L a → Polynomial k) (z : ι) (hz : z∈Γ) :
    see g S T (branch P H f) z = valAt g S T H z * see g S T (stitch β f) z := by
  have ht := hp.eq z hz
  rw [h.fact] at ht
  unfold valAt at *
  rw [map_mul] at ht
  simp only [see,branch,stitch,map_add,map_mul,eval_embed,eval_X,ht]
  change applyTo (g z) (S z) (T z) H * _ +
    (applyTo (g z) (S z) (T z) β * applyTo (g z) (S z) (T z) H * (g z).derivative) * _ =
    _ * (_ + applyTo (g z) (S z) (T z) β * (g z).derivative * _)
  ring

theorem branch_inj (h : Pure Q β H N a) (hc : IsRelPrime P Q) (hQ : Q≠0)
    (f : SplitIdx D B L a → Polynomial k) (he : branch P H f=0) : f=0 := by
  obtain ⟨he,hf⟩ := pure_split h hc hQ (fun _ hu => (sheet_support _ hu).1) he
  funext i
  cases i with
  | inl i =>
    have h₁ := pack_coeff (fun t : Col D B L => f (.inl t)) i
    rw [he] at h₁
    simpa using h₁.symm
  | inr i =>
    have h₁ := sheet_coeff (fun t : Stripe a B L => f (.inr t)) i
    rw [hf] at h₁
    simpa using h₁.symm

theorem branch_lin (h : Pure Q β H N a) (hc : IsRelPrime P Q) (hQ : Q≠0)
    (hp : Shape P Q a) (hd : B+a+1 ≤ D) (L : ℕ) :
    ∃ K : (SplitIdx D B L a → Polynomial k) →ₗ[Polynomial k]
        (Col (D+a) B L→Polynomial k), Function.Injective K ∧
        ∀ f, pack (K f)=branch P H f := by
  let x (f : SplitIdx D B L a→Polynomial k) (e : Col (D+a) B L) :=
    (branch P H f).coeff (key e)
  have ht (f : SplitIdx D B L a→Polynomial k) : pack (x f)=branch P H f :=
    unpack_eq _ (branch_size h hp hd f)
  let M : (SplitIdx D B L a→Polynomial k) →ₗ[Polynomial k] (Col (D+a) B L→Polynomial k) :=
    {toFun := x
     map_add' := by
       intro f y
       apply pack_inj
       rw [pack_add,ht,ht,ht]
       simp only [branch,pack,sheet,Pi.add_apply,map_add,add_mul,sum_add_distrib,mul_add]
       ring
     map_smul' := by
       intro r f
       change x (r • f) = r • x f
       apply pack_inj
       rw [pack_smul,ht,ht]
       simp only [branch,pack,sheet,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,←Finset.mul_sum]
       ring}
  refine ⟨M,?_,ht⟩
  apply (injective_iff_map_eq_zero M).mpr
  intro f hf
  have he : x f = 0 := hf
  apply branch_inj h hc hQ
  rw [←ht,he]
  simp [pack]

end
section
abbrev Deck (k ι : Type) [Field k] := Submodule (Polynomial k) (ι → Polynomial k)

def view (g : ι→Polynomial k) (S T : ι→k) (D B L : ℕ) :
    (Col D B L → Polynomial k) →ₗ[Polynomial k] (ι → Polynomial k) where
  toFun f := see g S T (pack f)
  map_add' := by
    intro f g
    funext z
    simp [pack_add,see]
  map_smul' := by
    intro c f
    funext z
    simp [pack_smul,see]

theorem view_mem (g : ι→Polynomial k) (S T : ι→k) {G : Poly k}
    (hG : limited D B L G) : see g S T G ∈ LinearMap.range (view g S T D B L) :=
  ⟨fun i => G.coeff (key i),congrArg (see g S T) (unpack_eq G hG)⟩

def push (c : ι → Polynomial k) :
    (ι → Polynomial k) →ₗ[Polynomial k] (ι → Polynomial k) where
  toFun f := fun z => c z * f z
  map_add' := by intro x y;funext z;simp [mul_add]
  map_smul' := by intro a x;funext z;simp [mul_left_comm]

theorem detects_push {W : Deck k ι}
    (h : detects Γ Δ W) (c : ι → Polynomial k) (hc : ∀z∈Γ,c z≠0) (hΔ : Δ⊆Γ) :
    detects Γ Δ (W.map (push c)) := by
  rintro _ ⟨f,hf,rfl⟩ hh z hz
  change c z * f z = 0
  rw [h f hf (fun w hw => (mul_eq_zero.mp (show c w*f w=0 from hh w hw)).resolve_left
      (hc _ (hΔ hw))) _ hz,mul_zero]

theorem inc_count (hd : B≤D) (a L : ℕ) :
    Fintype.card (Col (D+a) B L) = Fintype.card (SplitIdx D B L a) +
      a * (B+1) * (2*L+1) := by
  unfold SplitIdx Stripe
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.card_fin]
  have ht : tri B ≤ (B+1)*(D+1) := by
    unfold tri
    exact (Nat.div_le_self ..).trans (by rw [mul_comm B]; exact Nat.mul_le_mul_left _ (by omega))
  rw [card_formula _ _ _ (show B≤D+a by omega),card_formula _ _ _ hd,
    show D+a+1=D+1+a by omega, Nat.mul_add, show (B+1)*(D+1)+(B+1)*a-tri B = ((B+1)*(D+1)-tri B)+(B+1)*a by omega]
  ring

def silent (Γ : Finset ι) (k : Type) [Field k] : Deck k ι where
  carrier := {f | ∀z∈Γ, f z=0}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh z hz
    rw [Pi.add_apply,hf z hz,hh z hz,add_zero]
  smul_mem' := by
    intro r f hf z hz
    rw [Pi.smul_apply,hf z hz,smul_zero]

theorem detects_silent {W : Deck k ι}
    (h : detects Γ Δ W) (hΔ : Δ⊆Γ) : detects Γ Δ (W ⊔ silent Γ k) := by
  intro y hy
  obtain ⟨f,hf,g,hg,rfl⟩ := Submodule.mem_sup.mp hy
  change ∀ z∈Γ,g z=0 at hg
  intro hh z hz
  rw [Pi.add_apply,hg _ hz,add_zero]
  exact h f hf (fun w hw => by simpa only [Pi.add_apply,hg _ (hΔ hw),add_zero] using hh _ hw) _ hz

theorem jump (hc : Chart Γ g S T P Q a) (hp : Pure Q β H N a)
    (hcop : IsRelPrime P Q) (hQ : Q≠0) (hd : B+a+1≤D)
    {W : Deck k ι} (hW : detects Γ Δ W) (hΔ : Δ⊆Γ)
    (hs : ∀ G : Poly k, limited D (B+1) L G → see g S T G∈W) :
    ∃ Θ⊆Γ, Θ.card ≤ Δ.card+a*(B+1)*(2*L+1) ∧
      detects Γ Θ ((W.map (push (valAt g S T H)) ⊔ silent Γ k) ⊔ LinearMap.range (view g S T (D+a) B L)) := by
  obtain ⟨K,hk,he⟩ := branch_lin hp hcop hQ hc.toShape hd L
  have hn : ∀ z∈Γ, valAt g S T H z≠0 := by
    intro z hz hv
    apply hc.ne _ hz
    unfold valAt at *
    rw [hp.fact,map_mul,hv,mul_zero]
  have hf (f) : view g S T (D+a) B L (K f) ∈ W.map (push (valAt g S T H)) ⊔ silent Γ k := by
    let u := push (valAt g S T H) (see g S T (stitch β f))
    let v := view g S T (D+a) B L (K f)
    refine Submodule.mem_sup.mpr ⟨u,⟨_,hs _ (stitch_size hp hd f),rfl⟩,v-u,?_,by unfold v;abel⟩
    intro z hz
    rw [Pi.sub_apply,sub_eq_zero]
    change see g S T (pack (K f)) z = valAt g S T H z * see g S T (stitch β f) z
    rw [he]
    exact stitch_eval hp hc f z hz
  obtain ⟨Θ,ht,hc',hu⟩:=enlarge _ (detects_silent (detects_push hW _ hn hΔ) hΔ) hΔ _ K hk hf
  rw [inc_count (show B ≤ D by omega)] at hc'
  exact ⟨Θ,ht,by omega,hu⟩

end
section
def adjust (a B j L : ℕ) : ℕ :=
  a * (j*(2*B-j+1)/2) * (2*L+1)

theorem adjust_succ (a B L : ℕ) (hj : j+1≤B) :
    adjust a B (j+1) L = adjust a B j L + a*(B-j)*(2*L+1) := by
  have hi : (j+1)*(2*B-(j+1)+1) = j*(2*B-j+1) + (B-j)*2 := by
    have h₁ : 2*B-(j+1)+1 = (B-j)+B := by omega
    have h₂ : 2*B-j+1 = (B-j)+B+1 := by omega
    rw [h₁,h₂]
    conv_rhs => rhs;rw [mul_two]
    have h₃ : (B-j)+j=B := by omega
    rw [show (B-j)+B = (B-j)+((B-j)+j) by rw [h₃]]
    ring
  unfold adjust
  rw [hi,Nat.add_mul_div_right _ _ (by decide : 0<2)]
  ring

theorem certify (hc : Chart Γ g S T P Q a) (hp : Pure Q β H N a)
    (hcop : IsRelPrime P Q) (hQ : Q≠0) (hd : B+a ≤ D) (hb : 1≤B)
    (hl : 1≤L) (h : Data Γ g S T I site value (law P Q) (a+1) 1 N μ) (hj : j≤B) :
    ∃ Δ⊆Γ, Δ.card ≤ gap (a+1) 1 D B L + adjust a B j L ∧
      ∃ W : Deck k ι, detects Γ Δ W ∧
        (∀ G : Poly k, limited (D+j*a) (B-j) L G → see g S T G∈W) ∧
        ∀ G : Poly k, limited D B L G →
          (fun z => valAt g S T H z^j * see g S T G z)∈W := by
  induction j with
  | zero =>
    obtain ⟨Δ,hΔ,hk,_,ht⟩ := h.picked (D:=D) (B:=B) (L:=L)
      ⟨by omega,by omega,hl,by omega,by omega⟩
    refine ⟨Δ,hΔ,by simpa [adjust] using hk,LinearMap.range (view g S T D B L),?_,?_,?_⟩
    · rintro _ ⟨f,rfl⟩
      exact ht _ (pack_support f)
    · intro G hG
      exact view_mem g S T (by simpa using hG)
    · intro G hG
      simp only [pow_zero,one_mul]
      exact view_mem g S T hG
  | succ j ih =>
    obtain ⟨Δ,hΔ,hk,W,hw,hs,ht⟩ := ih (by omega)
    have hs' : ∀ G : Poly k, limited (D+j*a) (B-(j+1)+1) L G → see g S T G ∈ W := by
      rw [show B-(j+1)+1 = B-j by omega]
      exact hs
    obtain ⟨Θ,hΘ,hm,hc'⟩ := jump hc hp hcop hQ (by omega) hw hΔ hs'
    refine ⟨Θ,hΘ,?_,_,hc',?_,?_⟩
    · rw [adjust_succ a B L hj,←add_assoc]
      rw [show B-(j+1)+1 = B-j by omega] at hm
      exact hm.trans (Nat.add_le_add_right hk _)
    · intro G hG
      rw [Nat.succ_mul,←add_assoc] at hG
      exact Submodule.mem_sup_right (view_mem g S T hG)
    · intro G hG
      apply Submodule.mem_sup_left
      apply Submodule.mem_sup_left
      refine ⟨_,ht G hG,?_⟩
      funext z
      change valAt g S T H z*(valAt g S T H z^j*see g S T G z) =
        valAt g S T H z^(j+1)*see g S T G z
      ring

end
end
section
variable {β H : Four k} {J : ℕ}
section
variable {U : Type} [CommRing U] {φ : Four k →+* U}
variable {V : Type} [AddCommGroup V] [Module k V] {b : V →ₗ[k] Four k} {ℓ : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
def multiply (β : Four k) (J : ℕ) (b : V →ₗ[k] Four k) : V →ₗ[k] Four k where
  toFun x := β^J * b x
  map_add' := by intros;simp [mul_add]
  map_smul' := by intros;simp [mul_smul_comm]

theorem Pure.unit (h : Pure Q β H N a) (hh : IsUnit (φ (pderiv 1 Q))) :
    IsUnit (φ β) := by
  have hz : pderiv 1 β=0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h.zero)
  rw [h.fact,pderiv_mul,hz,zero_mul,zero_add,map_mul] at hh
  exact isUnit_of_mul_isUnit_left hh

theorem Section.elevate (ha : Section φ b a (L-J) (2*N))
    (h : Pure Q β H N a) (hh : IsUnit (φ (pderiv 1 Q))) (hl : J≤L) :
    Section φ (multiply β J b) a L ((2+J)*N) := by
  constructor
  · intro x hx
    change φ (β^J*b x)=0 at hx
    rw [map_mul,map_pow] at hx
    exact ha.inj x (((h.unit hh).pow J).mul_right_eq_zero.mp hx)
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.short)) (ha.xs x)).trans ?_)
    exact le_of_eq (by ring)
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.zero.le)) (ha.ys x)).trans ?_)
    simp
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.narrow.1)) (ha.ls x)).trans ?_)
    omega
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.narrow.2)) (ha.rs x)).trans ?_)
    omega

theorem multiply_plate (f : Fin ℓ → V) :
    staves (multiply β J b) ℓ f = (embed k β)^J * staves b ℓ f := by
  simp only [staves,multiply,LinearMap.coe_mk,AddHom.coe_mk,map_mul,map_pow,
    Finset.mul_sum,mul_assoc]

def Tight (g : ι→Polynomial k) (S T : ι→k) (Q β : Four k) (a D B L j J : ℕ)
    (I : Finset κ) (site : κ→k) (s : ℕ) (E : Space Γ k) : Prop :=
  ∀ f∈E, ∃ G : Poly k, limited (D+j*a) (B-j) (L-J+j) G ∧
    ∀ z:↥Γ, valAt g S T Q z.val^j*(mesh I site s*f z) =
      valAt g S T β z.val^J * see g S T G z.val

def Thin (P Q β : Four k) (a D B L j J : ℕ) (I : Finset κ)
    (site : κ→k) (n s : ℕ) (G : Poly k) : Prop :=
  ∃ W : Poly k, limited (D+j*a) (B-j) (L-J+j) W ∧
    piece P Q (mesh I site s * mesh I site n) j G = (embed k β)^J * W

end
section
variable [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Supply.layer_thin (hs : Supply P Q (mesh I site s * mesh I site n) a (L-J) N m)
    (hc : Chart Γ g S T P Q a) (h : Pure Q β H N a)
    (hd : B+a+J≤D) (hL : J≤L) (hJ : 2*J+1≤B)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 1≤j) (hj' : 2*j+1≤B) (hB : B≤2130706433) :
    ∃ W : Submodule k (Poly k), Module.Finite k W ∧
      (B-2*j)*(m*(L-J+1)^2)≤finrank k W ∧
      ∀ G∈W,Step Γ g S T P Q a D B L R j I site n s G ∧
        Thin P Q β a D B L j J I site n s G := by
  obtain ⟨U,hi,φ,hp,hq,hb,hx,V,hv,hm,hf,hl,b,ha⟩:=hs
  let ℓ := B-2*j
  have h₀ : a+(ℓ-1)+3+J≤D := by unfold ℓ;omega
  have h₁ : n*I.card+((2+J)*N+N*(a+(ℓ-1)))+N≤R := by
    have h₂:=Nat.mul_le_mul_left N h₀
    rw [show N*(a+(ℓ-1)+3+J) = (2+J)*N+N*(a+(ℓ-1))+N by ring] at h₂
    rw [mul_comm n]
    omega
  have hl' := ha.elevate h hb hL
  refine ⟨LinearMap.range (staves (multiply β J b) ℓ),inferInstance,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (staves_injective hl'.inj ℓ),
      Module.finrank_pi_fintype k (M:=fun _ : Fin ℓ => V),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_left _ hl
  rintro _ ⟨f,rfl⟩
  have hsize : a+(ℓ-1)≤D-1 := by unfold ℓ;omega
  refine ⟨⟨hj',extend (hl'.size f) hsize (by unfold ℓ;omega) le_rfl,?_,
    code_free hc.toShape hp hq hb hx hl'.inj (by omega) f⟩,?_⟩
  · intro z
    exact (Nat.add_le_add (Nat.add_le_add_left (hl'.weight f z.val (hu _ z.property)) _)
      (hu _ z.property)).trans h₁
  refine ⟨piece P Q (mesh I site s * mesh I site n) j (staves b ℓ f),?_,?_⟩
  · unfold piece
    refine extend (times (times (scalar _) (ha.size f)) (hc.slope_height j)) ?_ ?_ ?_
    · unfold ℓ;omega
    · unfold ℓ;omega
    · omega
  rw [multiply_plate]
  unfold piece
  ring

end
end
section
variable {β H : Four k} {J₀ : ℕ} {E : Space Γ k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
private theorem both {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module.Finite k M] [Module.Finite k N] :
    finrank k (M × N) = finrank k M+finrank k N := Module.finrank_prod
private theorem inj' {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (J : M →ₗ[k] N) (h : ∀ f,J f=0 → f=0) : Function.Injective J :=
  (injective_iff_map_eq_zero J).mpr h

theorem advance_thin (hc : Chart Γ g S T P Q a) (hd : 1≤D)
    (ht : Cuts Γ g S T (law P Q) (D+(j+1)*a) B (L+(j+1)))
    (h : legal g S T Q a D B L R j I site n s E) [Module.Finite k E]
    (hT : Tight g S T Q β a D B L j J₀ I site s E)
    {V : Submodule k (Poly k)} [Module.Finite k V]
    (hv : ∀ H∈V, Step Γ g S T P Q a D B L R (j+1) I site n s H ∧
      Thin P Q β a D B L (j+1) J₀ I site n s H) :
    ∃ E' : Space Γ k, Module.Finite k E' ∧ finrank k E+finrank k V=finrank k E' ∧
      legal g S T Q a D B L R (j+1) I site n s E' ∧ Tight g S T Q β a D B L (j+1) J₀ I site s E' := by
  let M := extra (Γ:=Γ) g (mesh I site n) (j+1) S T
  let J : (E × V) →ₗ[k] (↥Γ → Polynomial k) :=
    { toFun f := f.1.val + M f.2.val
      map_add' := by intros;simp;abel
      map_smul' := by intros;simp [smul_add] }
  have hi : Function.Injective J := by
    refine inj' (k:=k) (M:=E × V) (N:=↥Γ→Polynomial k) J ?_
    intro f hf
    have hx : f.1.val + M f.2.val = 0 := hf
    have hz : f.2.val=0 := detach hc hd ht h (hv _ f.2.property).1 f.1.property
      (G:=0) (by simp [limited]) (by
        intro z
        change mesh I site s*(f.1.val+M f.2.val) z=_
        rw [hx];simp [see])
    simp only [hz,map_zero,add_zero] at hx
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hz)
  refine ⟨LinearMap.range J,inferInstance,?_,⟨?_,?_⟩,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    exact (both (k:=k) (M:=E) (N:=V)).symm
  · rintro _ ⟨⟨f,H⟩,rfl⟩
    obtain ⟨hh,U,hU,hu⟩ := h.1 _ f.property
    let T₀ := piece P Q (mesh I site s * mesh I site n) (j+1) H.val
    have hb:=(hv _ H.property).1
    have ho:=hb.order
    have he : limited (D+(j+1)*a) (B-(j+1)) (L+(j+1)) T₀ := hb.piece_fit hc hd
    have hx (z : ↥Γ) : valAt g S T Q z.val^(j+1)*(mesh I site s*M H.val z)=see g S T T₀ z.val :=
      eval_extra hc H.val (j+1) z
    have hut : limited (D+j*a) (B-(j+1)+1) (L+j) U := by
      rwa [show B-(j+1)+1=B-j by omega]
    obtain ⟨U',hu',ev⟩ := hc.trade (by omega) hut
    refine ⟨?_,U' + T₀,?_,?_⟩
    · intro z
      have hp:=hb.small z
      exact ⟨(Polynomial.natDegree_add_le ..).trans (max_le (hh z).1 hp.1),
        dvd_add (hh z).2 hp.2⟩
    · exact plus (extend hu' (by rw [Nat.succ_mul];omega) le_rfl (by omega)) he
    intro z
    change _ * (mesh I site s * (f.val + M H.val) z) = _
    rw [Pi.add_apply,mul_add,mul_add,hx,show see g S T (U'+T₀) z.val=see g S T U' z.val+
      see g S T T₀ z.val from map_add _ _ _,←ev _ z.property,←hu,pow_succ]
    ring
  · rintro _ ⟨⟨f,H⟩,rfl⟩ G hG he
    have hz := detach hc hd ht h (hv _ H.property).1 f.property hG he
    change f.val+M H.val=0
    change ∀ z:↥Γ,mesh I site s*(f.val+M H.val) z=_ at he
    rw [hz,map_zero,add_zero] at he ⊢
    exact h.2 f.val f.property G hG he

  rintro _ ⟨⟨f,H⟩,rfl⟩
  obtain ⟨U,hU,hu⟩ := hT _ f.property
  obtain ⟨T₀,hT₀,hPiece⟩ := (hv _ H.property).2
  have ho := (hv _ H.property).1.order
  have hut : limited (D+j*a) (B-(j+1)+1) (L-J₀+j) U := by
    rwa [show B-(j+1)+1=B-j by omega]
  obtain ⟨U',hu',ev⟩ := hc.trade (by omega) hut
  refine ⟨U'+T₀,plus (extend hu' (by rw [Nat.succ_mul];omega) le_rfl (by omega)) hT₀,?_⟩
  intro z
  have hx : valAt g S T Q z.val^(j+1)*(mesh I site s*M H.val z)=
      see g S T (piece P Q (mesh I site s * mesh I site n) (j+1) H.val) z.val :=
    eval_extra hc H.val (j+1) z
  have hv' : see g S T ((embed k β)^J₀ * T₀) z.val =
      valAt g S T β z.val^J₀ * see g S T T₀ z.val := by
    simp [see,map_mul,map_pow,eval_embed,valAt]
  rw [hPiece,hv'] at hx
  change _ * (mesh I site s * (f.val + M H.val) z) = _
  rw [Pi.add_apply,mul_add,mul_add,hx,show see g S T (U'+T₀) z.val=see g S T U' z.val+
    see g S T T₀ z.val from map_add _ _ _,←ev _ z.property,pow_succ]
  rw [mul_comm (valAt g S T Q z.val ^ j),mul_assoc,hu]
  ring

end
section
variable {J : ℕ} {β H : Four k} [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Supply.reserve (hs : Supply P Q (mesh I site s * mesh I site n) a (L-J) N m)
    (hc : Chart Γ g S T P Q a)
    (hp : Pure Q β H N a) (hl : J+1≤L) (hJ : 2*J+1≤B) (hd : B+a+J≤D)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 2*j+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+j*a) B (L+j)) :
    ∃ E : Space Γ k, Module.Finite k E ∧
      j*(B-j-1)*(m*(L-J+1)^2)≤finrank k E ∧ legal g S T Q a D B L R j I site n s E ∧
        Tight g S T Q β a D B L j J I site s E := by
  induction j with
  | zero =>
    refine ⟨⊥,inferInstance,by simp,base_frame,?_⟩
    intro f hf
    rw [Submodule.mem_bot] at hf
    subst f
    exact ⟨0,by simp [limited],by simp [see]⟩
  | succ j ih =>
    have ht' : Cuts Γ g S T (law P Q) (D+j*a) B (L+j) := by
      intro G hg
      exact ht G (extend hg (by rw [Nat.succ_mul];omega) le_rfl (by omega))
    obtain ⟨E,hE,he,hh,he'⟩:=ih (by omega) ht'
    obtain ⟨V,hv,hl',hV⟩:=hs.layer_thin hc hp hd (by omega) hJ hr hu (by omega : 1≤j+1) hj hB
    letI : Module.Finite k E := hE
    letI : Module.Finite k V := hv
    obtain ⟨E',hf,ha,h'⟩:=advance_thin hc (by omega) ht hh he' hV
    refine ⟨E',hf,?_,h'⟩
    rw [←ha]
    have hnum : (j+1)*(B-(j+1)-1) = j*(B-j-1)+(B-2*(j+1)) := by
      have hx : B-j-1=B-(j+1)-1+1 := by omega
      rw [hx,mul_add,add_mul]
      omega
    rw [hnum,add_mul]
    exact Nat.add_le_add he hl'

theorem Supply.pureCurrent (hs : Supply P Q (mesh I site s * mesh I site n) a (L-J) N m)
    (hc : Chart Γ g S T P Q a) (hp : Pure Q β H N a) (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) (a+1) 1 N μ)
    (hd : B+a+J≤D) (hl : J+1≤L) (hr : N*D + I.card*n ≤ R)
    (hj : 2*J+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+J*a) B (L+J)) :
    Current Γ g S T I site value D B L n s R (J*(B-J-1)*(m*(L-J+1)^2))
      (gap (a+1) 1 D B L + adjust a B J L) := by
  obtain ⟨E,hE,he,hh,hT⟩ := hs.reserve hc hp hl hj hd hr h.height hj hB ht
  obtain ⟨Δ,hΔ,hk,W,hw,hs1,hs0⟩ := certify (L:=L) hc hp hcop hQ (by omega : B+a≤D) (by omega) (by omega) h (by omega : J≤B)
  refine ⟨Δ,hΔ,hk,E,hE,he,?_,?_⟩
  · intro f hf z
    have hx := (hh.1 _ hf).1 z
    exact ⟨hx.1,fun i hi _ => (mesh_div hi n).trans hx.2⟩
  intro h₀ f hf G hG hΔeq
  obtain ⟨U,hU,hu⟩:=hT _ hf
  rw [Nat.sub_add_cancel (by omega : J≤L)] at hU
  have huv (z:↥Γ) : valAt g S T H z.val^J*(mesh I site s*f z)=see g S T U z.val := by
    have hn := hc.ne _ z.property
    have ht : valAt g S T Q z.val = valAt g S T β z.val * valAt g S T H z.val := by
      unfold valAt
      rw [hp.fact,map_mul]
    rw [ht] at hn
    apply mul_left_cancel₀ (pow_ne_zero J (left_ne_zero_of_mul hn))
    have eq := hu z
    rw [ht,mul_pow,mul_assoc] at eq
    exact eq
  have hz := hw _ (W.sub_mem (hs1 _ hU) (hs0 _ hG)) (by
    intro z hz
    change see g S T U z - valAt g S T H z ^ J * see g S T G z = 0
    rw [←huv ⟨z,h₀ hz⟩,hΔeq ⟨z,hz⟩,sub_self])
  have ha (z:↥Γ): mesh I site s*f z=see g S T G z.val := by
    have hn := hc.ne _ z.property
    unfold valAt at hn
    rw [hp.fact,map_mul] at hn
    apply mul_left_cancel₀ (pow_ne_zero J (right_ne_zero_of_mul hn))
    exact (huv z).trans (sub_eq_zero.mp (hz _ z.property))
  have hf' := hh.2 f hf G hG ha
  refine ⟨hf',fun z hz => ?_⟩
  have eh : mesh I site s * f ⟨z,hz⟩=see g S T G z := ha ⟨z,hz⟩
  rw [←eh,hf',Pi.zero_apply,mul_zero]

end
end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
private theorem feeIron5 (u:ℕ) (hu:u≤6) :
    toll 346 79 14713 (529-u) + toll 122 79 14713 (81-u) ≤
      (toll 122 79 14713 (305-u) + toll 346 79 14713 (305-u)) + toll 346 79 14713 (81-u) + 111137588614 * Tensor.peak 4 u + 832128982961916 := by
  interval_cases u <;> decide +kernel

theorem endIron5 (h : Firm Γ g S T I site value P Q)
    (hd : 5=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 4)
    (hs : Supply P Q (mesh I site 224 * mesh I site 81) 4 14678 132162 m)
    (hc : (∑ i∈I,Tensor.peak 4 (μ i)) + 8590530 ≤
      1938376 + 13*altitude 132162 (law P Q) + 3*m) : False := by
  have ht : Chart Γ g S T P Q 4 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=127) (B:=80) (J:=36) (L:=14714)
    (R:=132162*127+altitude 132162 (law P Q)+I.card*81)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=224) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 81 224 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeIron5 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*1446231997280 + 14823983832838172160 +
    (224*I.card+14442705)*97202574520 + I.card*1829765070241200 +
    (∑ i∈I, (toll 122 79 14713 (305-μ i) + toll 346 79 14713 (305-μ i))) + 1548*(m*215473041) + I.card*33714777857400 + (∑ i∈I, toll 346 79 14713 (81-μ i)) ≤
    16399029087180255600 + I.card*346664758975200 + 224*I.card*146232936600 +
    I.card*641393204446800 + (∑ i∈I, toll 346 79 14713 (529-μ i)) + I.card*34454665053225 + (∑ i∈I, toll 122 79 14713 (81-μ i)) +
    264861000 * (16784574+altitude 132162 (law P Q)+I.card*81+1-14442705) at hx'
  have := h.size
  omega

end
end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {E R Q A : K[X][X]} {d N H x y z m : ℕ} {U F G : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def braidBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,twineFee false (μ i))+20*(5*N) ≤ 22*N+20*H ∨
  (∑i∈I,twineFee true (μ i))+16*(5*N) ≤ 22*N+16*H

theorem braid_total (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (ha : A.natDegree≤5) (hwA : weighted A N H) (hQA : IsRelPrime Q A)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 5*N≤H)
    (hD : weighted (Q*E) N (H+G.natDegree))
    (hn : Q*E≠0) (hl : (Q*E).natDegree≤5)
    (hrel : IsRelPrime R E) (hdisc : polarDisc 3 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    braidBill I μ H N := by
  have hq₀ := left_ne_zero_of_mul hn
  have he₀ := right_ne_zero_of_mul hn
  have hr₀ := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  rw [natDegree_mul hq₀ he₀,hQ] at hl
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw : weighted E N (2*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hE : E.natDegree≤2 := by omega
  obtain ⟨j,L,hL,hmode,h₀,h₄⟩ := twine_choice hQ ha he hQA
    (crest_weighted_iff.mp hx.le) hwA hH
  have ht := twine_total hQ hL hR ha hE hq hr he he' hU
    (crest_weighted_iff.mp hx.le) (crest_weighted_iff.mp hy.le) hw hrel hdisc
    hmode h₀ h₄ hi hμ hc hm
  unfold braidBill
  cases j
  · left
    norm_num [twineT,twineCap,twineB] at ht
    omega
  right
  norm_num [twineT,twineCap,twineB] at ht
  omega

end
section
variable {K : Type} [Field K] {Q R : K[X][X]} {a b : K} {U : K[X]}
  {w p k u d e : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
def cordV (s : Bool) (w : ℕ) := if s then w else w+1

theorem cord_exact (hw : ExactAt Q w) (hf : ¬ C «X» ∣ Q) (hp : Q.natDegree≤e) :
    ∃ s : Bool, cordV s w≤e ∧ (s=false → 1≤w) ∧ (s=true → Sharp Q w) ∧
      vertical_order Q (cordV s w) := by
  by_cases hs : (Q.coeff w).coeff 0 ≠ 0
  · have h : Sharp Q w := ⟨hw.low,hs⟩
    exact ⟨true,h.bound.trans hp,by simp,fun _ => h,flat.mpr (ordinary_fiber hw.low)⟩
  have hh : vertical_order Q (w+1) := by
    intro i hi
    by_cases h : i=w
    · rw [h]
      exact X_dvd_iff.mpr (not_ne_iff.mp hs)
    exact flat.mpr (ordinary_fiber hw.low) i (by omega)
  refine ⟨false,vertical_cap hp hf hh,?_,by simp,hh⟩
  intro _
  by_contra! h
  apply hw.high
  intro i
  by_cases hi : i=0
  · rw [hi,show w+1-0=1 by omega,pow_one]
    exact hh 0 (by omega)
  simp [show w+1-i=0 by omega]

abbrev cordLive (s : Bool) (u w p t : ℕ) := s=true ∧ t=0 ∧ u=w+p+1

theorem cord_live (hr : R.natDegree≤3) (hf : R.IsPrimitive)
    (hp : ExactAt (moved a b R) p) (hu : U≠0)
    (hs : s=true → Sharp (moved a b Q) w)
    (hv : vertical_order (moved a b (C U*(Q*R))) u)
    (h : cordLive s u w p (U.rootMultiplicity a)) :
    1≤p ∧ p+1≤R.natDegree ∧ boundPoint (Q*R) R U a b u := by
  obtain ⟨hs₀,ht,h₀⟩ := h
  have hq := hs hs₀
  have hh : vertical_order (moved a b R) (p+1) := by
    apply vertical_sharp hq
    rw [map_mul,moved_cast,map_mul] at hv
    rw [show w+(p+1)=u by omega]
    exact vertical_scalar hu hv ht
  have hv' : (moved a b R).natDegree≤R.natDegree+3-3 := by rw [moved_natDegree];omega
  have hf' := prim_moved hf a b
  have h₁ := fork_active (d:=R.natDegree+3) hp hh hv' hf'
  have h₂ : ¬ heavy (moved a b R) p := by
    intro h
    have := fork_heavy (d:=R.natDegree+3) hp h hv' hf'
    omega
  have hreg : regular (moved a b R) (p+1) :=
    ⟨by omega,by simpa using hp.low,hh,hp.high,by simpa using h₂⟩
  exact ⟨h₁.1,by omega,along_sharp hq ⟨ht,by rw [show u-w=p+1 by omega];exact hreg⟩⟩

end
section
variable {u w p t d : ℕ} {s j : Bool}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
def ropeA (j : Bool) := if j then 2 else 3
def ropeB (d : ℕ) (j : Bool) := if j then (if d=6 then 3 else 2) else 5
def ropeT (d : ℕ) (j : Bool) := if j then (if d=6 then 20 else 24) else 60
def ropeC (j : Bool) := if j then 3 else 6
def ropeM (j : Bool) := if j then 6 else 15
def ropeFee (d : ℕ) (j : Bool) (u : ℕ) :=
  if j then if d=6 then [0,0,3,12,24,39,59,77].getD u 0
    else [0,0,2,8,18,33,48,73,90].getD u 0
  else [0,0,3,11,26,51,81,136,171].getD u 0

private theorem rope_table (s b : Bool) :
    ∀d : Fin 8, 6≤d.val → ∀j : Bool, (j=true ∨ d.val=7) →
    ∀u : Fin 9, u.val≤d.val+1 → ∀w : Fin 4, ∀p : Fin 4, p.val≤d.val-4 →
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤d.val-4) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    let k := cordV s w
    ropeFee d j u ≤ ropeA j*floorDisc 3 w (twineV j k)+ropeB d j*(p.val*(u.val-w.val))+
      ropeC j*twineW j u w k+(ropeT d j*t+(if cordLive s u w p t then ropeM j else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem rope_bound (hd : 6≤d) (hd' : d≤7) (hj : j=true ∨ d=7) (hu : u≤d+1) (hw : w≤3)
    (hp : p≤d-4) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤d-4) :
    ropeFee d j u ≤ ropeA j*floorDisc 3 w (twineV j (cordV s w))+ropeB d j*(p*(u-w))+
      ropeC j*twineW j u w (cordV s w)+(ropeT d j*t+(if cordLive s u w p t then ropeM j else 0)) := by
  have h (b : Bool) := rope_table s b ⟨d,by omega⟩ hd j hj ⟨u,by omega⟩ hu
    ⟨w,by omega⟩ ⟨p,by omega⟩ hp hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {L V Q E R A : K[X][X]} {a b : K} {f U : K[X]}
  {w p k u t d N H x : ℕ} {j : Bool}
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
section
def skeinRes (d : ℕ) (j : Bool) (L Q A : K[X][X]) :=
  if j then resultant L A 1 d else resultant L Q 1 3

theorem skein_meet (hd : 6≤d) (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=d-4)
    (ha : A.natDegree≤d) (hq : Q.IsPrimitive)
    (he : (2:K)≠0) (hw : ExactAt (moved a b Q) w)
    (hmode : twineMode j L Q)
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hk : vertical_order (moved a b Q) k) :
    vertical_order (moved a b Q) (twineV j k) ∧
    («X»-C a)^twineW j u w k ∣ skeinRes d j L Q A := by
  by_cases h : twineHigh j k
  · rw [twineV,twineW,if_pos h,if_pos h]
    cases j
    · have h₀ : k=3 := by simpa [twineHigh] using h
      rw [h₀] at hk
      have h₁ : L=hasseDeriv 2 Q := hmode
      have h₂ : Koala29.Contact.Syl.ordinary (moved a b L) 1 := by rw [h₁];exact center_pass hk
      refine ⟨hk,?_⟩
      have hx := moved_resultant (R:=L) a b hQ.le
      rw [hL] at hx
      have hz := order_resultant (q:=3) (show 1≤1 by decide) h₂ hw.low
      rw [one_mul] at hz
      rw [skeinRes,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,←xd_taylor,←hx]
      exact hz
    have h₀ : 2≤k := by unfold twineHigh at h;omega
    obtain ⟨V,f,hv,hf⟩ := (show ∃ V : K[X][X], ∃ f : K[X], Q=L*V ∧ hasseDeriv 2 Q=C f*L from hmode)
    obtain ⟨h₁,h₂⟩ := knot_moved hQ hq hL hv hf he
      (show vertical_order (moved a b Q) 2 from fun i hi => hk i (by omega))
    refine ⟨h₁,?_⟩
    have h₃ := (knot_center hQ hL hv hf).1
    have hx := moved_resultant (R:=L) a b ha
    rw [hL] at hx
    rw [skeinRes,if_pos rfl,if_pos rfl,←xd_taylor,←hx]
    rw [hv,map_mul,map_mul,map_mul,moved_cast,show
      C (taylor a U)*(moved a b L*moved a b V*moved a b R)=
      moved a b L*(C (taylor a U)*(moved a b V*moved a b R)) by ring] at hc
    have h₄ : (C (taylor a U)*(moved a b V*moved a b R)).natDegree+2≤d := by
      exact (Nat.add_le_add_right ((natDegree_C_mul_le ..).trans natDegree_mul_le) _).trans
        (by rw [moved_natDegree,moved_natDegree,h₃,hR];omega)
    have hz := linear_result (by rw [moved_natDegree,hL]) h₄ (show 1≤1 by decide) h₂ hc
    rwa [mul_one] at hz
  rw [twineV,twineW,if_neg h,if_neg h,pow_zero]
  exact ⟨hk,one_dvd _⟩

def skeinCap (d : ℕ) (j : Bool) (N H x : ℕ) := if j then H+d*x else 3*N+4*x

theorem skein_choice (hQ : Q.natDegree=3) (ha : A.natDegree≤d)
    (he : ((3:ℕ):K)≠0) (hrel : IsRelPrime Q A)
    (hqw : weighted Q N (3*N+x)) (hw : weighted A N H) (hH : d*N≤H) :
    ∃ j L, (j=true ↔ (hasseDeriv 2 Q).primPart∣Q) ∧ L.natDegree=1 ∧ twineMode j L Q ∧ skeinRes d j L Q A≠0 ∧
      (skeinRes d j L Q A).natDegree≤skeinCap d j N H x := by
  let T := hasseDeriv 2 Q
  have ht := center_line (e:=2) hQ he
  have hT : T.natDegree=1 := ht
  have h₀ := ne_zero_of_natDegree_gt (by omega : 0<T.natDegree)
  have htw : weighted T N (1*N+x) := center_weight (e:=2) hqw
  have hL : T.primPart.natDegree=1 := by rw [natDegree_primPart,hT]
  have hi := line_prim_irred hL (isPrimitive_primPart T)
  by_cases hc : T.primPart∣Q
  · have hmode : twineMode true T.primPart Q := by
      obtain ⟨V,hV⟩ := hc
      exact ⟨V,T.content,hV,eq_C_content_mul_primPart T⟩
    have h₁ := Koala29.Contact.resultant_ne_of_isRelPrime
      (by omega : 0<T.primPart.natDegree) ha (hrel.of_dvd_left hc)
    rw [hL] at h₁
    refine ⟨true,T.primPart,⟨fun _ => hc,fun _ => rfl⟩,hL,hmode,h₁,?_⟩
    have h₂ : weighted T.primPart N (1*N+x) := by
      have hx := crest_weighted_iff.mpr htw
      nth_rw 1 [eq_C_content_mul_primPart T] at hx
      rw [crest_mul (C_ne_zero.mpr (mt content_eq_zero_iff.mp h₀))
        (ne_zero_of_natDegree_gt (by omega : 0<T.primPart.natDegree))] at hx
      exact crest_weighted_iff.mp (by omega)
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
    rw [hz] at hw
    have hv := degree_resultant h₂ hw
    rw [one_mul,←hz] at hv
    exact hv
  have h₁ := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<T.primPart.natDegree) hQ.le (hi.isRelPrime_iff_not_dvd.mpr hc)
  rw [hL] at h₁
  refine ⟨false,T,⟨by simp,fun h => (hc h).elim⟩,hT,rfl,?_,?_⟩
  · change resultant T Q 1 3≠0
    nth_rw 1 [eq_C_content_mul_primPart T]
    rw [resultant_C_mul_left]
    exact mul_ne_zero (pow_ne_zero _ (mt content_eq_zero_iff.mp h₀)) h₁
  change (resultant T Q 1 3).natDegree≤3*N+4*x
  have hh := degree_resultant htw hqw
  omega

end
section
def ropeTest (d : ℕ) (j : Bool) (L Q R E A : K[X][X]) :=
  (polarDisc 3 Q)^(ropeA j)*(resultant R E (d-4) (d-3))^(ropeB d j)*
    (skeinRes d j L Q A)^(ropeC j)

theorem rope_order (hd : 6≤d) (hd' : d≤7) (hj : j=true ∨ d=7) (hu : u≤d+1)
    (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=d-4)
    (ha : A.natDegree≤d) (hE : E.natDegree≤d-3)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : U≠0)
    (hmode : twineMode j L Q)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(ropeFee d j u-(ropeT d j*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then ropeM j else 0))) ∣ ropeTest d j L Q R E A := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  obtain ⟨h₀,h₃⟩ := skein_meet hd hQ hL hR ha hq he' hw hmode hc hk₁
  rw [map_mul,moved_cast,map_mul] at hB
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (twineV j (cordV s w))) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low h₀
  have h₂ : («X»-C a)^(p*(u-w)) ∣ resultant R E (d-4) (d-3) := by
    have hx := moved_resultant (R:=R) a b hE
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    rw [map_mul] at hD
    exact order_resultant hp' hp.low (exact_cut hw hD)
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee := rope_bound hd hd' hj hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ (ropeA j))
    (pow_dvd_pow_of_dvd h₂ (ropeB d j))) (pow_dvd_pow_of_dvd h₃ (ropeC j))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (p*(u-w)),
    mul_comm (twineW ..),mul_comm (floorDisc ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
end
section
variable {K : Type} [Field K] {L E R Q A : K[X][X]} {d N H x y z m : ℕ} {j : Bool} {U F G : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def ropeHeight (d : ℕ) (j : Bool) (N H x y z : ℕ) :=
  ropeA j * (2*(3*N+2*x)) + ropeB d j * ((d-4)*((d-3)*N+z)+(d-3)*y) +
    ropeC j * skeinCap d j N H x

theorem rope_total (hd : 6≤d) (hd' : d≤7) (hj : j=true ∨ d=7)
    (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=d-4)
    (ha : A.natDegree≤d) (hE : E.natDegree≤d-3)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N ((d-4)*N+y))
    (hw'' : weighted E N ((d-3)*N+z))
    (hrel : IsRelPrime R E) (hdisc : polarDisc 3 Q≠0)
    (hmode : twineMode j L Q) (h₀ : skeinRes d j L Q A≠0)
    (h₁ : (skeinRes d j L Q A).natDegree ≤ skeinCap d j N H x)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,ropeFee d j (μ i)) ≤ ropeHeight d j N H x y z+
      ropeT d j*(∑i∈I,U.rootMultiplicity (site i))+ropeM j*J.card := by
  have hv := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) hE hrel
  rw [hR] at hv
  have hn : ropeTest d j L Q R E A≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv)) (pow_ne_zero _ h₀)
  let s (i : ι) := ropeT d j*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then ropeM j else 0
  let f (i : ι) := ropeFee d j (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (ropeTest d j L Q R E A).natDegree :=
    charge_length hn hi (fun i h =>
      rope_order hd hd' hj (hμ i h) hQ hL hR ha hE hq hr he he' hU hmode
        (hc i h).2.1 (hc i h).2.2 (hm i h))
  rw [ropeTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv))
    (pow_ne_zero _ h₀),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hv),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₅ := degree_resultant hw' hw''
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have htot : (∑i∈I,f i) ≤ ropeHeight d j N H x y z :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₅))
      (Nat.mul_le_mul_left _ h₁))
  have hs : ∑ i∈I,s i = ropeT d j*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = ropeM j*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E R Q A : K[X][X]} {d N H x y z m : ℕ} {U F G : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def centralCubic (P : K[X][X]) : Prop := (hasseDeriv 2 P).primPart∣P

def ropeBill (I : Finset ι) (μ : ι→ℕ) (d H N m : ℕ) :=
  if d=6 then (∑i∈I,ropeFee 6 true (μ i))+29*(6*N) ≤ 48*N+29*H+6*m
  else (∑i∈I,ropeFee 7 false (μ i))+75*(7*N) ≤ 96*N+75*H+15*m ∨
    (∑i∈I,ropeFee 7 true (μ i))+33*(7*N) ≤ 57*N+33*H+6*m

theorem coil_total (hd : 6≤d) (hd' : d≤7)
    (hj : centralCubic Q ∨ d=7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=d-4)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (ha : A.natDegree≤d) (hwA : weighted A N H) (hQA : IsRelPrime Q A)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : d*N≤H)
    (hD : weighted (Q*E) N (H+G.natDegree))
    (hn : Q*E≠0) (hl : (Q*E).natDegree≤d)
    (hrel : IsRelPrime R E) (hdisc : polarDisc 3 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+(d-4)*G.natDegree) :
    ropeBill I μ d H N m := by
  have hq₀ := left_ne_zero_of_mul hn
  have he₀ := right_ne_zero_of_mul hn
  have hr₀ := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  rw [natDegree_mul hq₀ he₀,hQ] at hl
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw : weighted E N ((d-3)*N+(z+G.natDegree-x)) := by
    apply crest_weighted_iff.mp
    interval_cases d <;> omega
  have hE : E.natDegree≤d-3 := by omega
  obtain ⟨j,L,hj',hL,hmode,h₀,h₄⟩ := skein_choice hQ ha he hQA
    (crest_weighted_iff.mp hx.le) hwA hH
  have ht := rope_total hd hd' (hj.imp_left hj'.mpr) hQ hL hR ha hE hq hr he he' hU
    (crest_weighted_iff.mp hx.le) (crest_weighted_iff.mp hy.le) hw hrel hdisc
    hmode h₀ h₄ hi hμ hc hm
  dsimp only at ht
  unfold ropeBill
  interval_cases d
  · have hj₀ : j=true := hj'.mpr (hj.resolve_right Dp)
    rw [hj₀] at ht
    norm_num [ropeHeight,ropeT,ropeM,ropeA,ropeB,ropeC,skeinCap] at ht ⊢
    omega
  cases j
  · rw [if_neg Dp]
    left
    norm_num [ropeHeight,ropeT,ropeM,ropeA,ropeB,ropeC,skeinCap] at ht ⊢
    omega
  rw [if_neg Dp]
  right
  norm_num [ropeHeight,ropeT,ropeM,ropeA,ropeB,ropeC,skeinCap] at ht ⊢
  omega

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_coil [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hd : 6≤d) (hd' : d≤7) (he : e+1=d)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hj : centralCubic Q ∨ d=7)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : d*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤d+1)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      ropeBill I μ d (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=d-4 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((d-4:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks'
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have he₂' : (2:Frozen k)≠0 := by simpa using he₂
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨«Z»,V,hz,hZ,hW,hM⟩ := angle_normal ha hB e N ht
  obtain ⟨E,rfl,hE,hrel⟩ := extract_angle hfq (by omega : 0<R.natDegree) hz hQ hn
  exact coil_total hd hd' hj hqd hrd hfq hfr ha hwA hQA he₃ he₂' hU hw hH hW hE hZ hrel hdq
    hi' hμ hc hM hu h₇

end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
inductive Weft
  | wide | light | double | pin | pair | thin
deriving DecidableEq

namespace Weft

def d : Weft → ℕ
  | .wide => 7
  | .light => 7
  | .double => 7
  | .pin => 6
  | .pair => 6
  | .thin => 6

def q : Weft → ℕ
  | .wide => 4
  | .light => 4
  | .double => 4
  | .pin => 4
  | .pair => 4
  | .thin => 3

def s : Weft → ℕ
  | .wide => 0
  | .light => 1
  | .double => 2
  | .pin => 1
  | .pair => 2
  | .thin => 1

def a : Weft → ℕ
  | .wide => 1
  | .light => 5
  | .double => 2
  | .pin => 5
  | .pair => 1
  | .thin => 2

def b : Weft → ℕ
  | .wide => 1
  | .light => 5
  | .double => 1
  | .pin => 8
  | .pair => 1
  | .thin => 1

def c : Weft → ℕ
  | .wide => 2
  | .light => 4
  | .double => 2
  | .pin => 4
  | .pair => 1
  | .thin => 1

def m : Weft → ℕ
  | .wide => 1
  | .light => 5
  | .double => 2
  | .pin => 0
  | .pair => 0
  | .thin => 2

def t : Weft → ℕ
  | .wide => 12
  | .light => 24
  | .double => 6
  | .pin => 21
  | .pair => 3
  | .thin => 6

def cost : Weft → ℕ
  | .wide => 22
  | .light => 38
  | .double => 8
  | .pin => 33
  | .pair => 4
  | .thin => 9

def top : Weft → ℕ
  | .wide => 42
  | .light => 88
  | .double => 14
  | .pin => 70
  | .pair => 6
  | .thin => 16

def fee : Weft → ℕ → ℕ
  | .wide => fun u => [0, 0, 2, 6, 12, 21, 31, 50, 64].getD u 0
  | .light => fun u => [0, 0, 5, 15, 25, 45, 69, 94, 126].getD u 0
  | .double => fun u => [0, 0, 0, 1, 4, 8, 12, 17, 22].getD u 0
  | .pin => fun u => [0, 0, 5, 15, 31, 51, 72, 93].getD u 0
  | .pair => fun u => [0, 0, 0, 1, 3, 5, 7, 10].getD u 0
  | .thin => fun u => [0, 0, 1, 4, 8, 13, 18, 25].getD u 0

def r (o : Weft) := o.d-1-o.q
def l (o : Weft) := o.q-o.s

theorem layout (o : Weft) : 6≤o.d ∧ o.d≤7 ∧ 3≤o.q ∧ o.q≤4 ∧ o.s≤2 ∧
    2≤o.l ∧ o.l≤4 ∧ 1≤o.r ∧ o.r≤2 ∧ o.q+o.r+1=o.d ∧ o.s+o.l=o.q := by
  cases o <;> decide

def share (o : Weft) (u i j : ℕ) (v : Bool) :=
  if o.s=0 then j*(u-(i+j))
  else if o.s=1 then u*i
  else floorDisc 2 i (cordV v i)

def charge (o : Weft) (u i j p : ℕ) (v h : Bool) :=
  o.a * floorDisc o.l j (cordV h j) + o.b * (p*(u-(i+j))) + o.c * o.share u i j v

private theorem weft_table (o : Weft) :
    ∀u : Fin (o.d+2), ∀i : Fin (o.s+1), ∀j : Fin (o.l+1), ∀p : Fin (o.r+1),
    ∀v h : Bool, cordV v i≤o.s → cordV h j≤o.l → (v=false → 1≤ i.val) → (h=false → 1≤j.val) →
    ∀b : Bool, (b=true → u.val≤ i.val+j.val+p.val+1) →
    (v=true → h=true → b=true → u.val=i.val+j.val+p.val+1 → 1≤p.val ∧ p.val+1≤o.r) →
    let t := if b then 0 else max 1 (u.val-1-(i.val+j.val)-p.val)
    o.fee u ≤ o.charge u i j p v h + (o.t*t+
      (if cordLive (v && h) u (i.val+j.val) p t then o.m else 0)) := by
  cases o <;> decide +kernel

theorem bound (o : Weft) {u i j p t : ℕ} {v h : Bool}
    (hu : u≤o.d+1) (hi : i≤o.s) (hj : j≤o.l) (hp : p≤o.r)
    (hv : cordV v i≤o.s) (hh : cordV h j≤o.l)
    (hv' : v=false → 1≤ i) (hh' : h=false → 1≤j)
    (ht : u-1≤t+(i+j+p)) (hs : cordLive (v && h) u (i+j) p t → 1≤p ∧ p+1≤o.r) :
    o.fee u ≤ o.charge u i j p v h +
      (o.t*t+(if cordLive (v && h) u (i+j) p t then o.m else 0)) := by
  have h₀ := weft_table o ⟨u,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨p,by omega⟩ v h hv hh hv' hh'
  dsimp only at h₀
  by_cases hz : t=0
  · subst t
    exact h₀ true (fun _ => by omega) (fun a b _ he => hs ⟨by simp [a,b],rfl,he⟩)
  have h₁ := h₀ false (by simp) (by simp)
  simp only [cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-(i+j)-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end Weft
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Weft
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {L W R E A : K[X][X]} {α β : K} {U : K[X]}
    {o : Weft} {v h : Bool} {u i j N H x y z : ℕ}
open scoped Classical
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
section
def link (o : Weft) (W L E A : K[X][X]) :=
  if o.s=0 then resultant L E o.l (o.r+1)
  else if o.s=1 then resultant W A 1 o.d
  else polarDisc 2 W

def ceiling (o : Weft) (N H x y z : ℕ) :=
  if o.s=0 then o.l*((o.r+1)*N+z)+(o.r+1)*y
  else if o.s=1 then H+o.d*x
  else 2*N+2*x

theorem link_local (hW : W.natDegree=o.s) (hL : L.natDegree=o.l) (hR : R.natDegree=o.r)
    (ha : A.natDegree≤o.d) (hE : E.natDegree≤o.r+1) (he : ((2:ℕ):K)≠0)
    (hw : ExactAt (moved α β W) i) (hl : ExactAt (moved α β L) j)
    (hv : vertical_order (moved α β W) (cordV v i))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved α β A-«X»*moved α β (C U*(W*L*R))) (u-1+2))
    (hi : i≤o.s) (hj : j≤o.l)
    (hm : Koala29.Contact.Syl.ordinary (moved α β E) (u-(i+j))) :
    («X»-C α)^o.share u i j v ∣ o.link W L E A := by
  have h₀ := o.layout
  unfold link share
  split
  · have hx := moved_resultant (R:=L) α β hE
    rw [hL] at hx
    rw [←xd_taylor,←hx]
    exact order_resultant hj hl.low hm
  split
  · rename_i hs
    have hx := moved_resultant (R:=W) α β ha
    rw [hW,hs] at hx
    rw [←xd_taylor,←hx]
    rw [map_mul,map_mul,map_mul,moved_cast,show
      C (taylor α U)*(moved α β W*moved α β L*moved α β R)=
      moved α β W*(C (taylor α U)*(moved α β L*moved α β R)) by ring] at hc
    have h₁ : (C (taylor α U)*(moved α β L*moved α β R)).natDegree+2≤o.d := by
      exact (Nat.add_le_add_right ((natDegree_C_mul_le ..).trans natDegree_mul_le) _).trans
        (by rw [moved_natDegree,moved_natDegree,hL,hR];omega)
    exact linear_result (by rw [moved_natDegree,hW,hs]) h₁ (by omega) hw.low hc
  have h₂ : W.natDegree=2 := by omega
  rw [←xd_taylor,←polarDisc_moved α β (e:=1) h₂ he]
  exact floor_disc hw.low hv

theorem link_size (hW : W.natDegree=o.s) (hL : L.natDegree=o.l) (ha : A.natDegree≤o.d)
    (hE : E.natDegree≤o.r+1) (he : ((2:ℕ):K)≠0)
    (hw : weighted W N (o.s*N+x)) (hl : weighted L N (o.l*N+y))
    (hwE : weighted E N ((o.r+1)*N+z))
    (hA : weighted A N H) (hh : o.d*N≤H)
    (hQA : IsRelPrime W A) (hdisc : IsRelPrime W W.derivative)
    (hrel : o.s=0 → IsRelPrime L E) :
    o.link W L E A≠0 ∧ (o.link W L E A).natDegree ≤ o.ceiling N H x y z := by
  have h₀ := o.layout
  unfold link ceiling
  split
  · rename_i hs
    have hx := Koala29.Contact.resultant_ne_of_isRelPrime
      (by omega : 0<L.natDegree) hE (hrel hs)
    rw [hL] at hx
    exact ⟨hx,degree_resultant hl hwE⟩
  split
  · rename_i hs
    have hx := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<W.natDegree) ha hQA
    rw [hW,hs] at hx
    refine ⟨hx,?_⟩
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hh
    rw [hb] at hA
    rw [hs] at hw
    have hv := degree_resultant hw hA
    rw [one_mul,←hb] at hv
    exact hv
  have hs : o.s=2 := by omega
  rw [hs] at hw hW
  exact ⟨(simple_axis Dp hW he hdisc).2.1,
    by simpa only [one_mul] using polarDisc_height (e:=1) hw⟩

end
section
def test (o : Weft) (W L R E A : K[X][X]) :=
  (polarDisc o.l L)^o.a * (resultant R E o.r (o.r+1))^o.b * (o.link W L E A)^o.c

theorem test_order (hu : u≤o.d+1)
    (hW : W.natDegree=o.s) (hL : L.natDegree=o.l) (hR : R.natDegree=o.r)
    (ha : A.natDegree≤o.d) (hE : E.natDegree≤o.r+1)
    (hw : W.IsPrimitive) (hl : L.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((2:ℕ):K)≠0) (he' : (o.l:K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved α β (C U*(W*L*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved α β A-«X»*moved α β (C U*(W*L*R))) (u-1+2))
    (hD : Koala29.Contact.Syl.ordinary (moved α β (W*L*E)) u) :
    («X»-C α)^(o.fee u-(o.t*U.rootMultiplicity α+
      (if boundPoint (W*L*R) R U α β u then o.m else 0))) ∣ o.test W L R E A := by
  have h₀ := o.layout
  obtain ⟨i,hi,hi'⟩ := pick_exact (moved_full α β hw)
  obtain ⟨j,hj,hj'⟩ := pick_exact (moved_full α β hl)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full α β hr)
  rw [moved_natDegree,hW] at hi'
  rw [moved_natDegree,hL] at hj'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨v,hv,hv',hs,hv₀⟩ := cord_exact (e:=o.s) hi (prim_moved hw α β) (by rw [moved_natDegree,hW])
  obtain ⟨h,hh,hh',hs',hh₀⟩ := cord_exact (e:=o.l) hj (prim_moved hl α β) (by rw [moved_natDegree,hL])
  rw [map_mul,moved_cast,map_mul,map_mul] at hB
  rw [map_mul,map_mul] at hD
  have ht := exact_le ((hi.mul hj).mul hp) (ordinary_scalar hU hB)
  have hm := exact_cut (hi.mul hj) hD
  have h₁ : («X»-C α)^(floorDisc o.l j (cordV h j)) ∣ polarDisc o.l L := by
    obtain ⟨e,he₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : o.l≠0)
    rw [he₀] at hL he' ⊢
    rw [←xd_taylor,←polarDisc_moved α β (e:=e) hL he']
    exact floor_disc hj.low hh₀
  have h₂ : («X»-C α)^(p*(u-(i+j))) ∣ resultant R E o.r (o.r+1) := by
    have hx := moved_resultant (R:=R) α β hE
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    exact order_resultant hp' hp.low hm
  have h₃ := link_local hW hL hR ha hE he hi hj hv₀ hc hi' hj' hm
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ o.a)
    (pow_dvd_pow_of_dvd h₂ o.b)) (pow_dvd_pow_of_dvd h₃ o.c)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (p*(u-(i+j))),
    mul_comm (share ..),mul_comm (floorDisc ..)] at h₄
  have hq (hx : (v && h)=true) : Sharp (moved α β (W*L)) (i+j) := by
    rw [map_mul]
    exact (hs (Bool.and_eq_true_iff.mp hx).1).mul (hs' (Bool.and_eq_true_iff.mp hx).2)
  have hv₁ := cord_live (by omega : R.natDegree≤3) hr hp hU hq (vertical_contact hc)
  have hfee := bound o hu hi' hj' hp' hv hh hv' hh' (by omega : u-1≤U.rootMultiplicity α+(i+j+p))
    (fun k => ⟨(hv₁ k).1,by rw [←hR];exact (hv₁ k).2.1⟩)
  unfold charge at hfee
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  by_cases hk : cordLive (v && h) u (i+j) p (U.rootMultiplicity α)
  · rw [if_pos hk] at hfee
    rw [if_pos (hv₁ hk).2.2]
    omega
  rw [if_neg hk] at hfee
  omega

end
end
section
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ} {f w : ℕ}
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def budget (o : Weft) (N H x y z w : ℕ) :=
  o.a * ((o.l-1)*(o.l*N+2*y)) + o.b * (o.r*((o.r+1)*N+w)+(o.r+1)*z) +
    o.c * o.ceiling N H x y w

theorem test_total (hW : W.natDegree=o.s) (hL : L.natDegree=o.l) (hR : R.natDegree=o.r)
    (ha : A.natDegree≤o.d) (hE : E.natDegree≤o.r+1)
    (hw : W.IsPrimitive) (hl : L.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((2:ℕ):K)≠0) (he' : (o.l:K)≠0) (hU : U≠0)
    (hwW : weighted W N (o.s*N+x)) (hwL : weighted L N (o.l*N+y))
    (hwR : weighted R N (o.r*N+z)) (hwE : weighted E N ((o.r+1)*N+w))
    (hwA : weighted A N H) (hH : o.d*N≤H)
    (hQA : IsRelPrime W A) (hdisc : IsRelPrime W W.derivative)
    (hdiscl : polarDisc o.l L≠0) (hrel : o.s=0 → IsRelPrime L E) (hRE : IsRelPrime R E)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤o.d+1)
    (hc : gates I site value μ A (C U*(W*L*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (W*L*E)) (μ i)) :
    let J := I.filter fun i => boundPoint (W*L*R) R U (site i) (value i) (μ i)
    (∑i∈I,o.fee (μ i)) ≤ o.budget N H x y z w+
      o.t*(∑i∈I,U.rootMultiplicity (site i))+o.m*J.card := by
  have h₀ := o.layout
  obtain ⟨h₁,h₂⟩ := link_size hW hL ha hE he hwW hwL hwE hwA hH hQA hdisc hrel
  have hv := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) hE hRE
  rw [hR] at hv
  have hn : o.test W L R E A≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdiscl) (pow_ne_zero _ hv)) (pow_ne_zero _ h₁)
  let s (i : ι) := o.t*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (W*L*R) R U (site i) (value i) (μ i) then o.m else 0
  let f (i : ι) := o.fee (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (o.test W L R E A).natDegree :=
    charge_length hn hi (fun i h =>
      test_order (hμ i h) hW hL hR ha hE hw hl hr he he' hU
        (hc i h).2.1 (hc i h).2.2 (hm i h))
  rw [test,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdiscl) (pow_ne_zero _ hv))
    (pow_ne_zero _ h₁),natDegree_mul (pow_ne_zero _ hdiscl) (pow_ne_zero _ hv),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₅ := degree_resultant hwR hwE
  have h₆ : (polarDisc o.l L).natDegree≤(o.l-1)*(o.l*N+2*y) := by
    obtain ⟨e,he₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : o.l≠0)
    rw [he₀] at hwL ⊢
    exact polarDisc_height (e:=e) hwL
  have htot : (∑i∈I,f i) ≤ o.budget N H x y z w :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₅))
      (Nat.mul_le_mul_left _ h₂))
  have hs : ∑ i∈I,s i = o.t*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = o.m*(I.filter fun i =>
      boundPoint (W*L*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {F G : K[X]} {M : ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def bill (o : Weft) (I : Finset ι) (μ : ι→ℕ) (H N M : ℕ) :=
  (∑i∈I,o.fee (μ i))+o.cost*(o.d*N) ≤ o.top*N+o.cost*H+o.m*M

theorem balance (o : Weft) {e b₀ g h «Z» : ℕ}
    (h₁ : x+y+z+f+g≤e) (h₂ : H=o.d*N+e)
    (h₃ : b₀≤f) (h₄ : h≤M+o.r*g)
    (h₅ : «Z»≤o.budget N H x y z (e+g-(x+y))+o.t*b₀+o.m*h) :
    «Z»+o.cost*(o.d*N)≤o.top*N+o.cost*H+o.m*M := by
  cases o <;> norm_num [budget,ceiling,l,r,s,q,d,a,b,c,t,m,cost,top] at * <;> omega

theorem close (hW : W.natDegree=o.s) (hL : L.natDegree=o.l) (hR : R.natDegree=o.r)
    (ha : A.natDegree≤o.d) (hw : W.IsPrimitive) (hl : L.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((2:ℕ):K)≠0) (he' : (o.l:K)≠0) (hU : F*G≠0)
    (hwA : weighted A N H) (hH : o.d*N≤H)
    (hB : weighted (C (F*G)*(W*L*R)) N (H-N))
    (hD : weighted (W*L*E) N (H+G.natDegree))
    (hn : W*L*E≠0) (hd : (W*L*E).natDegree≤o.d)
    (hQA : IsRelPrime W A) (hdisc : IsRelPrime W W.derivative)
    (hdiscl : polarDisc o.l L≠0) (hrel : o.s=0 → IsRelPrime L E) (hRE : IsRelPrime R E)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤o.d+1)
    (hc : gates I site value μ A (C (F*G)*(W*L*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (W*L*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (W*L*R) R (F*G) (site i) (value i) (μ i)).card ≤ M+o.r*G.natDegree) :
    o.bill I μ H N M := by
  have h₀ := o.layout
  have hq₀ := left_ne_zero_of_mul hn
  have hw₀ := left_ne_zero_of_mul hq₀
  have hl₀ := right_ne_zero_of_mul hq₀
  have he₀ := right_ne_zero_of_mul hn
  have hr₀ := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  rw [natDegree_mul hq₀ he₀,natDegree_mul hw₀ hl₀,hW,hL] at hd
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀,crest_mul hw₀ hl₀] at h₁
  rw [crest_mul hq₀ he₀,crest_mul hw₀ hl₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hw₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hl₀)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hW] at hx
  rw [hL] at hy
  rw [hR] at hz
  obtain ⟨e,h₄⟩ := Nat.exists_eq_add_of_le hH
  have h₅ : o.d*N=o.s*N+o.l*N+o.r*N+N := by
    rw [←Nat.add_mul,←Nat.add_mul,← Nat.succ_mul,show (o.s+o.l+o.r).succ=o.d by omega]
  have h₆ : x+y+z+F.natDegree+G.natDegree≤e := by omega
  have hwE : weighted E N ((o.r+1)*N+(e+G.natDegree-(x+y))) := by
    apply crest_weighted_iff.mp
    rw [Nat.succ_mul]
    omega
  have ht := test_total hW hL hR ha (by omega : E.natDegree≤o.r+1) hw hl hr he he' hU
    (crest_weighted_iff.mp hx.le) (crest_weighted_iff.mp hy.le)
    (crest_weighted_iff.mp hz.le) hwE hwA hH hQA hdisc hdiscl hrel hRE hi hμ hc hm
  exact balance o h₆ h₄ hS hJ ht

end
end
end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R W L : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem collect [Infinite k] [CharP k 2130706433] (N : ℕ)
    (o : Weft) (he : e+1=o.d)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=o.q)
    (hWL : Q=W*L) (hW : W.natDegree=o.s) (hI : o.s=0 → Irreducible Q)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤o.d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : o.d*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤o.d+1)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e o.d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      o.bill I μ (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have h₀₀ := o.layout
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=o.r := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have hfr : R.IsPrimitive := fun f hv => hf _ (hv.trans
    (show R∣fixedPlane k P₀ by rw [hsplit];exact dvd_mul_left R Q))
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he' : (o.l:Frozen k)≠0 := small_degree (by omega) (by omega)
  have hfq : Q.IsPrimitive := fun f hv => hf _ (hv.trans h₀)
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨«Z»,V,hz,hZ,hW',hM⟩ := angle_normal ha hB e N ht
  obtain ⟨E,rfl,hE,hrel⟩ := extract_angle hfq (by omega : 0<R.natDegree) hz hQ hn
  have hq₀ := left_ne_zero_of_mul hE
  have hrel' (hs : o.s=0) : IsRelPrime Q E := by
    apply (hI hs).isRelPrime_iff_not_dvd.mpr
    intro hd
    have he₀ := right_ne_zero_of_mul hE
    have hx := natDegree_le_of_dvd hd he₀
    rw [natDegree_mul hq₀ he₀] at hZ
    have hq' : o.q=4 := by cases o <;> first | rfl | cases hs
    omega
  rw [hWL] at hq₀
  have hL : L.natDegree=o.l := by
    rw [hWL,natDegree_mul (left_ne_zero_of_mul hq₀) (right_ne_zero_of_mul hq₀)] at hqd
    omega
  have hq₁ : W∣Q := by rw [hWL];exact dvd_mul_right W L
  have hq₂ : L∣Q := by rw [hWL];exact dvd_mul_left L W
  have hfw : W.IsPrimitive := fun f hv => hfq _ (hv.trans hq₁)
  have hs₁ : IsRelPrime W W.derivative := by
    rw [hWL,mul_comm W L] at hks'
    exact relay_simple hks'
  have hs₂ : IsRelPrime L L.derivative := by
    rw [hWL] at hks'
    exact relay_simple hks'
  obtain ⟨hfl,hdisc,_⟩ := simple_axis (by omega) hL he' hs₂
  rw [hWL] at hE hW' hZ hM hw hc h₇
  exact close (o:=o) hW hL hrd ha hfw hfl hfr he₂ he' hU hwA hH hw hW' hE hZ
    (hQA.of_dvd_left hq₁) hs₁ hdisc (fun h => (hrel' h).of_dvd_left hq₂) hrel hi' hμ hc hM hu h₇

end
section
variable {K : Type} [Field K] {L W R E A : K[X][X]} {α β : K} {U : K[X]}
    {o : Weft} {v h : Bool} {u i j N H x y z : ℕ}
open scoped Classical
variable {P Q : K[X][X]}
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
theorem bisect (hf : Q.IsPrimitive) (hq : 0<Q.natDegree) (hn : ¬Irreducible Q) :
    ∃ U V, Q=U*V ∧ 1≤U.natDegree ∧ 2*U.natDegree≤Q.natDegree := by
  have h₀ : ¬ IsUnit Q := fun h => by have := natDegree_eq_zero_of_isUnit h;omega
  have h₁ : ¬ ∀ U V, Q=U*V → IsUnit U ∨ IsUnit V := fun h => hn ⟨h₀,fun {a b} h' => h a b h'⟩
  push Not at h₁
  obtain ⟨U,V,hu,hU,hV⟩ := h₁
  have hd (T : K[X][X]) (ht : T∣Q) (h : ¬IsUnit T) : 1≤T.natDegree := by
    by_contra! hc
    rw [eq_C_of_natDegree_eq_zero (show T.natDegree=0 by omega)] at ht h
    exact h (isUnit_C.mpr (hf _ ht))
  have hx := hd U (by rw [hu];exact dvd_mul_right ..) hU
  have hy := hd V (by rw [hu];exact dvd_mul_left ..) hV
  have he : Q.natDegree=U.natDegree+V.natDegree := by
    rw [hu,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)) (ne_zero_of_natDegree_gt (by omega : 0<V.natDegree))]
  by_cases h : U.natDegree≤V.natDegree
  · exact ⟨U,V,hu,hx,by omega⟩
  exact ⟨V,U,by rw [hu,mul_comm],hy,by omega⟩

theorem select_order {d : ℕ} (hf : Q.IsPrimitive)
    (h : (d=7 ∧ Q.natDegree=4) ∨ (d=6 ∧ 3≤Q.natDegree ∧ Q.natDegree≤4 ∧ ¬Irreducible Q)) :
    ∃ (o : Weft), ∃ W L, o.d=d ∧ Q.natDegree=o.q ∧ Q=W*L ∧ W.natDegree=o.s ∧
      (o.s=0 → Irreducible Q) := by
  by_cases hn : Irreducible Q
  · obtain ⟨hd,hq⟩ := h.resolve_right (fun ht => ht.2.2.2 hn)
    exact ⟨.wide,1,Q,hd.symm,hq,(one_mul _).symm,natDegree_one,fun _ => hn⟩
  obtain ⟨W,L,hs,hw,hl⟩ := bisect hf (by omega) hn
  rcases h with ⟨hd,hq⟩|⟨hd,hq,hq',_⟩
  · rcases (by omega : W.natDegree=1 ∨ W.natDegree=2) with h₁|h₁
    · exact ⟨.light,W,L,hd.symm,hq,hs,h₁,by intro h; cases h⟩
    exact ⟨.double,W,L,hd.symm,hq,hs,h₁,by intro h; cases h⟩
  rcases (by omega : Q.natDegree=3 ∨ Q.natDegree=4) with h₀|h₀
  · exact ⟨.thin,W,L,hd.symm,h₀,hs,by change W.natDegree=1; omega,by intro h; cases h⟩
  rcases (by omega : W.natDegree=1 ∨ W.natDegree=2) with h₁|h₁
  · exact ⟨.pin,W,L,hd.symm,h₀,hs,h₁,by intro h; cases h⟩
  exact ⟨.pair,W,L,hd.symm,h₀,hs,h₁,by intro h; cases h⟩

end
end Aster71.Plane.Cramer.Tensor.Weft
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
private theorem feeWoolWide (u:ℕ) (hu:u≤8) :
    toll 703 167 10337 (1191-u) + toll 171 167 10337 (127-u) ≤
      (toll 171 167 10337 (659-u) + toll 703 167 10337 (659-u)) + toll 703 167 10337 (127-u) + 69641570700 * Tensor.Weft.fee .wide u + 4960974151557396 := by
  interval_cases u <;> decide +kernel

theorem endWoolWide (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 6)
    (hs : Supply P Q (mesh I site 532 * mesh I site 127) 6 10334 132162 m)
    (hc : (∑ i∈I,Tensor.Weft.fee .wide (μ i)) + 20352948 ≤
      5550804 + 22*altitude 132162 (law P Q) + 1*m) : False := by
  have ht : Chart Γ g S T P Q 6 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=178) (B:=168) (J:=4) (L:=10338)
    (R:=132162*178+altitude 132162 (law P Q)+I.card*127)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=532) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 127 532 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWoolWide (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*1589006259792 + 23932802125207958976 +
    (532*I.card+22644735)*127191696863 + I.card*9015061409617172 +
    (∑ i∈I, (toll 171 167 10337 (659-μ i) + toll 703 167 10337 (659-μ i))) + 652*(m*106812225) + I.card*68884690516215 + (∑ i∈I, toll 703 167 10337 (127-μ i)) ≤
    26871745444004378190 + I.card*927650158676150 + 532*I.card*185907822387 +
    I.card*3084643325309301 + (∑ i∈I, toll 703 167 10337 (1191-μ i)) + I.card*83333570092864 + (∑ i∈I, toll 171 167 10337 (127-μ i)) +
    82625292 * (23524836+altitude 132162 (law P Q)+I.card*127+1-22644735) at hx'
  have := h.size
  omega

end Aster71.Plane.Cramer.Sieve.River
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
section
private theorem feeWoolThin (u:ℕ) (hu:u≤7) :
    toll 214 66 12261 (297-u) + toll 104 66 12261 (77-u) ≤
      (toll 104 66 12261 (187-u) + toll 214 66 12261 (187-u)) + toll 214 66 12261 (77-u) + 80569701809 * Tensor.Weft.fee .thin u + 103569994988463 := by
  interval_cases u <;> decide +kernel

theorem endWoolThin (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 110 * mesh I site 77) 5 12232 132162 m)
    (hc : (∑ i∈I,Tensor.Weft.fee .thin (μ i)) + 7136748 ≤
      2114592 + 9*altitude 132162 (law P Q) + 2*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=110) (B:=67) (J:=30) (L:=12262)
    (R:=132162*110+altitude 132162 (law P Q)+I.card*77)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=110) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 77 110 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWoolThin (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*725320450656 + 6317427189459636120 +
    (110*I.card+13729485)*67188309974 + I.card*328400291525834 +
    (∑ i∈I, (toll 104 66 12261 (187-μ i) + toll 214 66 12261 (187-μ i))) + 1080*(m*149646289) + I.card*18011302992299 + (∑ i∈I, toll 214 66 12261 (77-μ i)) ≤
    7254733753168347072 + I.card*93306402404754 + 110*I.card*83910987814 +
    I.card*130592661352459 + (∑ i∈I, toll 214 66 12261 (297-μ i)) + I.card*18525155446772 + (∑ i∈I, toll 104 66 12261 (77-μ i)) +
    193134375 * (14537820+altitude 132162 (law P Q)+I.card*77+1-13729485) at hx'
  have := h.size
  omega

end
section
private theorem feeWoolPin (u:ℕ) (hu:u≤7) :
    toll 1126 309 11854 (1272-u) + toll 750 309 11854 (520-u) ≤
      (toll 750 309 11854 (896-u) + toll 1126 309 11854 (896-u)) + toll 1126 309 11854 (520-u) + 787519504178 * Tensor.Weft.fee .pin u + 2408125064365107 := by
  interval_cases u <;> decide +kernel

theorem endWoolPin (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 376 * mesh I site 520) 5 11855 132162 m)
    (hc : (∑ i∈I,Tensor.Weft.fee .pin (μ i)) + 26168076 ≤
      9251340 + 33*altitude 132162 (law P Q) + 0*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=756) (B:=310) (J:=0) (L:=11855)
    (R:=132162*756+altitude 132162 (law P Q)+I.card*520)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=376) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 520 376 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWoolPin (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*25988143637875 + 1530262480510236706500 +
    (376*I.card+92718600)*328667365517 + I.card*27106076092313088 +
    (∑ i∈I, (toll 750 309 11854 (896-μ i) + toll 1126 309 11854 (896-μ i))) + 0*(m*140564736) + I.card*3789979927388928 + (∑ i∈I, toll 1126 309 11854 (520-μ i)) ≤
    1560983013927250048512 + I.card*11827812120224256 + 376*I.card*384283460413 +
    I.card*12893936324465664 + (∑ i∈I, toll 1126 309 11854 (1272-μ i)) + I.card*3794821960849920 + (∑ i∈I, toll 750 309 11854 (520-μ i)) +
    0 * (99914472+altitude 132162 (law P Q)+I.card*520+1-92718600) at hx'
  have := h.size
  omega

end
section
private theorem feeWoolPair (u:ℕ) (hu:u≤7) :
    toll 911 246 11967 (1138-u) + toll 500 246 11967 (316-u) ≤
      (toll 500 246 11967 (727-u) + toll 911 246 11967 (727-u)) + toll 911 246 11967 (316-u) + 3343273629696 * Tensor.Weft.fee .pair u + 4881267945748480 := by
  interval_cases u <;> decide +kernel

theorem endWoolPair (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 411 * mesh I site 316) 5 11968 132162 m)
    (hc : (∑ i∈I,Tensor.Weft.fee .pair (μ i)) + 3171888 ≤
      792972 + 4*altitude 132162 (law P Q) + 0*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=506) (B:=247) (J:=0) (L:=11968)
    (R:=132162*506+altitude 132162 (law P Q)+I.card*316)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=411) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 316 411 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWoolPair (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*13373094518784 + 538664115354955898880 +
    (411*I.card+56344380)*251788528004 + I.card*17528384391099289 +
    (∑ i∈I, (toll 500 246 11967 (727-μ i) + toll 911 246 11967 (727-μ i))) + 0*(m*143256961) + I.card*1080401166030661 + (∑ i∈I, toll 911 246 11967 (316-μ i)) ≤
    554735153114256451584 + I.card*5708149967005213 + 411*I.card*313097151404 +
    I.card*6933489930758014 + (∑ i∈I, toll 911 246 11967 (1138-μ i)) + I.card*1082669496751135 + (∑ i∈I, toll 500 246 11967 (316-μ i)) +
    0 * (66873972+altitude 132162 (law P Q)+I.card*316+1-56344380) at hx'
  have := h.size
  omega

end
section
private theorem feeWoolLight (u:ℕ) (hu:u≤8) :
    toll 357 137 10407 (535-u) + toll 146 137 10407 (113-u) ≤
      (toll 146 137 10407 (324-u) + toll 357 137 10407 (324-u)) + toll 357 137 10407 (113-u) + 24920064000 * Tensor.Weft.fee .light u + 593160720091456 := by
  interval_cases u <;> decide +kernel

theorem endWoolLight (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 6)
    (hs : Supply P Q (mesh I site 211 * mesh I site 113) 6 10399 132162 m)
    (hc : (∑ i∈I,Tensor.Weft.fee .light (μ i)) + 35155092 ≤
      11630256 + 38*altitude 132162 (law P Q) + 5*m) : False := by
  have ht : Chart Γ g S T P Q 6 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=153) (B:=138) (J:=9) (L:=10408)
    (R:=132162*153+altitude 132162 (law P Q)+I.card*113)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=211) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 113 211 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWoolLight (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*1173500584512 + 15066003817806963456 +
    (211*I.card+20148465)*106622540503 + I.card*1431945727641779 +
    (∑ i∈I, (toll 146 137 10407 (324-μ i) + toll 357 137 10407 (324-μ i))) + 1152*(m*108160000) + I.card*46989999075138 + (∑ i∈I, toll 357 137 10407 (113-μ i)) ≤
    17177114682685245540 + I.card*284789744635690 + 211*I.card*130089966200 +
    I.card*543557722793610 + (∑ i∈I, toll 357 137 10407 (535-μ i)) + I.card*55617151324763 + (∑ i∈I, toll 146 137 10407 (113-μ i)) +
    150631812 * (20220786+altitude 132162 (law P Q)+I.card*113+1-20148465) at hx'
  have := h.size
  omega

end
section
private theorem feeWoolDouble (u:ℕ) (hu:u≤8) :
    toll 266 75 10489 (412-u) + toll 96 75 10489 (72-u) ≤
      (toll 96 75 10489 (242-u) + toll 266 75 10489 (242-u)) + toll 266 75 10489 (72-u) + 62155050300 * Tensor.Weft.fee .double u + 227370717554800 := by
  interval_cases u <;> decide +kernel

theorem endWoolDouble (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 6)
    (hs : Supply P Q (mesh I site 170 * mesh I site 72) 6 10469 132162 m)
    (hc : (∑ i∈I,Tensor.Weft.fee .double (μ i)) + 7401072 ≤
      1850268 + 8*altitude 132162 (law P Q) + 2*m) : False := by
  have ht : Chart Γ g S T P Q 6 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=103) (B:=76) (J:=21) (L:=10490)
    (R:=132162*103+altitude 132162 (law P Q)+I.card*72)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=170) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 72 170 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWoolDouble (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*497601332200 + 4123788848575687200 +
    (170*I.card+12837960)*61729081442 + I.card*515100937448097 +
    (∑ i∈I, (toll 96 75 10489 (242-μ i) + toll 266 75 10489 (242-μ i))) + 1134*(m*109620900) + I.card*12208745532087 + (∑ i∈I, toll 266 75 10489 (72-μ i)) ≤
    4934868610892183964 + I.card*98018417639142 + 170*I.card*80710539732 +
    I.card*186809094125082 + (∑ i∈I, toll 266 75 10489 (412-μ i)) + I.card*13071954590370 + (∑ i∈I, toll 96 75 10489 (72-μ i)) +
    174477996 * (13612686+altitude 132162 (law P Q)+I.card*72+1-12837960) at hx'
  have := h.size
  omega

end
end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem slate_fee71 (u:ℕ) (hu:u≤8) :
    toll 561 221 10266 (832-u) + toll 234 221 10266 (178-u) ≤
      (toll 234 221 10266 (505-u) + toll 561 221 10266 (505-u)) + toll 561 221 10266 (178-u) + 242788551389*Tensor.onyx (u) + 2212422862714836 := by
  interval_cases u <;> decide +kernel

private theorem Data.slate71 (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : Cuts Γ g S T F 568 222 10267)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 925134≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.onyx (μ i))+11101608 ≤ 3436212+12*altitude 132162 F) : False := by
  have w : Room 7 1 241 222 10267 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=327) w hc hit 178 327 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => slate_fee71 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*2913462616671 + 59973837405862649100 +
    (327*I.card+31738290)*166517257841 + I.card*5352041058735024 +
    (∑ i∈I, (toll 234 221 10266 (505-μ i) + toll 561 221 10266 (505-μ i))) + 0 + I.card*177871394474800 + (∑ i∈I, toll 561 221 10266 (178-μ i)) ≤
    65203583228072898816 + I.card*1062028785584592 + 327*I.card*202484182079 +
    I.card*2037459982776720 + (∑ i∈I, toll 561 221 10266 (832-μ i)) + I.card*213520002805680 + (∑ i∈I, toll 234 221 10266 (178-μ i)) at ht
  omega

private theorem slate_fee72 (u:ℕ) (hu:u≤8) :
    toll 571 222 10264 (870-u) + toll 222 222 10264 (172-u) ≤
      (toll 222 222 10264 (521-u) + toll 571 222 10264 (521-u)) + toll 571 222 10264 (172-u) + 1315863369800*(u-4) + 2579773634053075 := by
  interval_cases u <;> decide +kernel

private theorem Data.slate72 (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : Cuts Γ g S T F 578 223 10265)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 925134≤altitude 132162 F)
    (hf : (∑ i∈I, (μ i-4))+1850268 ≤ 264324+2*altitude 132162 F) : False := by
  have w : Room 7 1 229 223 10265 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=349) w hc hit 172 349 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => slate_fee72 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*2631726739600 + 51476511865134249600 +
    (349*I.card+30668460)*165765487664 + I.card*5846286604394880 +
    (∑ i∈I, (toll 222 222 10264 (521-μ i) + toll 571 222 10264 (521-μ i))) + 0 + I.card*158831984380212 + (∑ i∈I, toll 571 222 10264 (172-μ i)) ≤
    56422410813536689152 + I.card*1030574889747648 + 349*I.card*204144727645 +
    I.card*2190446742241800 + (∑ i∈I, toll 571 222 10264 (870-μ i)) + I.card*199367587734444 + (∑ i∈I, toll 222 222 10264 (172-μ i)) at ht
  omega

private theorem slate_fee73 (u:ℕ) (hu:u≤8) :
    toll 757 263 10189 (1173-u) + toll 275 263 10189 (209-u) ≤
      (toll 275 263 10189 (691-u) + toll 757 263 10189 (691-u)) + toll 757 263 10189 (209-u) + 660189923800*Tensor.cube (u) + 5894276153031200 := by
  interval_cases u <;> decide +kernel

private theorem Data.slate73 (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : Cuts Γ g S T F 764 264 10190)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 925134≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.cube (μ i))+5550804 ≤ 1224974+6*altitude 132162 F) : False := by
  have w : Room 7 1 282 264 10190 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=482) w hc hit 209 482 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => slate_fee73 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*3961139542800 + 95883026827027915200 +
    (482*I.card+37265745)*194677544415 + I.card*12711048195677715 +
    (∑ i∈I, (toll 275 263 10189 (691-μ i) + toll 757 263 10189 (691-μ i))) + 0 + I.card*282724863249465 + (∑ i∈I, toll 757 263 10189 (209-μ i)) ≤
    103049996980481428230 + I.card*2091944747014650 + 482*I.card*247329809745 +
    I.card*4649607918953550 + (∑ i∈I, toll 757 263 10189 (1173-μ i)) + I.card*343501675930665 + (∑ i∈I, toll 275 263 10189 (209-μ i)) at ht
  omega

private theorem slate_fee74 (u:ℕ) (hu:u≤8) :
    toll 226 73 10512 (357-u) + toll 73 73 10512 (51-u) ≤
      (toll 73 73 10512 (204-u) + toll 226 73 10512 (204-u)) + toll 226 73 10512 (51-u) + 61340358795*Tensor.stamp (u) + 181436602601104 := by
  interval_cases u <;> decide +kernel

private theorem Data.slate74 (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : Cuts Γ g S T F 233 74 10513)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 925134≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.stamp (μ i))+4625670 ≤ 925134+5*altitude 132162 F) : False := by
  have w : Room 7 1 80 74 10513 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=153) w hc hit 51 153 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => slate_fee74 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*306701793975 + 1972670361439098900 +
    (153*I.card+9093555)*58094052825 + I.card*364533304334500 +
    (∑ i∈I, (toll 73 73 10512 (204-μ i) + toll 226 73 10512 (204-μ i))) + 0 + I.card*5384276154572 + (∑ i∈I, toll 226 73 10512 (51-μ i)) ≤
    2563644483021682200 + I.card*55020609954100 + 153*I.card*75245382507 +
    I.card*125150621705872 + (∑ i∈I, toll 226 73 10512 (357-μ i)) + I.card*6251274283800 + (∑ i∈I, toll 73 73 10512 (51-μ i)) at ht
  omega

theorem Data.no_plate (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : ∀D b L : ℕ,D+b*7+2*7*(L+b)≤148980 → Cuts Γ g S T F D b L)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 7*132162≤altitude 132162 F)
    (hf : Tensor.plate I μ (altitude 132162 F) 132162) : False := by
  rcases hf with hf|hf|hf|hf
  · exact h.slate71 (hc _ _ _ Dp) hit hsize hμ hh hf
  · exact h.slate72 (hc _ _ _ Dp) hit hsize hμ hh hf
  · exact h.slate73 (hc _ _ _ Dp) hit hsize hμ hh hf
  exact h.slate74 (hc _ _ _ Dp) hit hsize hμ hh hf

end Aster71.Plane.Cramer.Sieve
end
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
open Cramer Cramer.Sieve
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d : ℕ}
theorem Firm.simple_all (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 5≤d) (hu : d≤7)
    (hb : (polar k B).natDegree+1=d)
    {P : (Frozen k)[X][X]} (hp : P∣polar k B) (hf : P.IsPrimitive) :
    IsRelPrime P P.derivative := by
  by_cases hd' : d≤6
  · exact h.simple_den hd hl hd' hb hp hf
  have hx : d=7 := by omega
  rw [hx] at hd hb
  by_contra hn
  have hB := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  obtain ⟨U,hU,h₀,h₁,h₂⟩ := Tensor.double_divisor hB hp hf
    (fun j hj hj' => Tensor.small_degree hj (by omega)) hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hs := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  obtain ⟨h₃,h₄⟩ := polar_weights A B 132162
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc := Tensor.plate_cost (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) ha (by omega : (polar k B).natDegree=6) (polar_prime h.reduced) h₃ h₄ hh
    (fun j hj hj' => Tensor.small_degree hj (by omega)) hU h₂ hi
    (fun i _ => center_contact_pow (hμ i).1) hs h.frozen_samples h.size
  exact (h.sieve_data hd hμ).1.no_plate (h.mixed_cuts hd) h.hits h.size hs hh hc

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
