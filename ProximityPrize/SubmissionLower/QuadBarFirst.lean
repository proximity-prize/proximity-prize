import ProximityPrize.SubmissionLower.QuadLoomFiveEarnings
import ProximityPrize.SubmissionLower.QuadJetAltitude
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadLensWedge
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadTensorPlait
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
open Koala29.Contact.Syl Pentagon
variable [Infinite k] [CharP k 2130706433] {μ:α→ℕ} {δ cap:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem Firm.pent_bound (h:Firm Γ g S T I site value A B)
    (hδ:δ=max (degreeOf 1 A) (degreeOf 1 B+1)) (he:degreeOf 1 B+2 ≤ δ)
    (hμ : ∀ i, mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ mc («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B))
    (Δ:Finset k) (hΔ:Δ⊆Γ) (hc:2*(2*194310)^2*cap<Δ.card) :
    Lens.Budget I Δ (Pent.graph I site value g) μ δ (altitude 132162 (law A B)) cap := by
  have hr := radial_budget (μ:=μ) h.reduced h.live hδ (polar_natDegree B) he h.sites
    (fun i _=>(hμ i).1) 132162
  exact h.pent_budget hδ hr.1 Δ hΔ hc (h.lens_window hδ he hμ Δ hΔ)

theorem Firm.no_eight (h:Firm Γ g S T I site value A B)
    (hδ:8=max (degreeOf 1 A) (degreeOf 1 B+1)) (he:degreeOf 1 B+2 ≤ 8) : False := by
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hq := h.pent_bound hδ he hμ Γ (Subset.refl Γ)
    (h.pent_large (Δ:=Γ) (by omega))
  exact hq.eight

theorem Firm.pent_high (h:Firm Γ g S T I site value A B)
    (ha:degreeOf 1 A=5) (hb:degreeOf 1 B=3) :
    ∃ μ:α→ℕ, Pent.High Γ g S T I site value A B μ (altitude 132162 (law A B)) := by
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hδ : 5=max (degreeOf 1 A) (degreeOf 1 B+1) := by omega
  have he : degreeOf 1 B+2 ≤ 5 := by omega
  have hh := polar_weights A B 132162
  have hl : 5*132162 ≤ altitude 132162 (law A B) := hδ ▸ law_altitude A h.live 132162
  refine ⟨μ,h,ha,hb,fun i _=>(hμ i).1,hh.1,hh.2,hl,?_,?_⟩
  · exact h.pent_row (μ:=μ) ha hb (fun i _=>(hμ i).1) hh.1 hh.2 hl
      (fun Δ hΔ hc=>h.pent_bound hδ he hμ Δ hΔ hc)
  exact fun Δ hΔ hc=>h.pent_bound hδ he hμ Δ hΔ (h.pent_large hc)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Extra
open MvPolynomial Finset Module
open scoped Classical
variable {k : Type} [Field k] {ι κ : Type} {D B L n p q a s : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
private theorem step_lower (J : Finset κ) (site : κ → k)
    (hs : Set.InjOn site ↑J) (n : κ → ℕ) {P : Polynomial k} (hP : P ≠ 0)
    (h : ∀ i ∈ J, (px-pc (site i))^(n i) ∣ P) : (∑ i∈J,n i) ≤ P.natDegree := by
  have hv : (∏ i ∈ J, (px-pc (site i))^(n i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=k))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hh := Polynomial.natDegree_le_of_dvd hv hP
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hh
  simpa [Polynomial.natDegree_pow,Nat.mul_comm] using hh

/-- Retain only the coefficients from degree m up. Any nonzero polynomial
in a coordinate of the given subspace has a nonzero leading coefficient there. -/
private theorem step_band {Δ : Finset ι} (U : Submodule k (↥Δ → Polynomial k))
    (R m : ℕ) (h : ∀ f ∈ U, ∀ z, f z ≠ 0 → m ≤ (f z).natDegree ∧ (f z).natDegree ≤ R) :
    finrank k U ≤ Δ.card*(R+1-m) := by
  let T : U →ₗ[k] ((↥Δ × Fin (R+1-m)) → k) :=
    { toFun := fun f i => (f.val i.1).coeff (m + i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add]
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_smul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    funext z
    change f.val z = 0
    by_contra hn
    obtain ⟨hl,hu⟩ := h f.val f.property z hn
    let i : Fin (R+1-m) := ⟨(f.val z).natDegree-m,by omega⟩
    have he := congrFun hf (z,i)
    change (f.val z).coeff (m+((f.val z).natDegree-m)) = 0 at he
    rw [Nat.add_sub_of_le hl] at he
    exact Polynomial.leadingCoeff_ne_zero.mpr hn he
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

theorem charge_image (Δ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (I : Finset κ)
    (site value : κ→k) (D B L N A R : ℕ) (n : κ → ℕ) (hs : Set.InjOn site ↑I)
    (hdeg : ∀ z∈Δ,(g z).natDegree ≤ N)
    (bonus : κ→ι→ℕ)
    (hit : ∀ z∈Δ, A ≤ ∑ i∈I, if (g z).eval (site i)=value i then n i else bonus i z)
    (ha : A ≤ R) (U : Submodule k (Col D B L→Polynomial k)) [Module.Finite k U]
    (hu : ∀ f∈U, (∀ e,(f e).natDegree+N*(e.val.1.1+e.val.1.2) ≤ R) ∧
      ∀ i∈I, C (px-pc (site i)) ^ (n i) ∣ tube (site i) (value i) (pack f))
    (hz : ∀f∈U,∀i∈I,∀z∈Δ,(px-pc (site i))^(bonus i z) ∣ read (g z) (S z) (T z) f) :
    ∃ E : U →ₗ[k] (↥Δ→Polynomial k),
      (∀ f z, E f z = eval ![g z.val,(g z.val).derivative,pc (S z.val),pc (T z.val)] (pack f.val)) ∧
      finrank k (LinearMap.range E) ≤ Δ.card * (R+1-A) := by
  let E : U →ₗ[k] (↥Δ → Polynomial k) :=
    { toFun := fun f z => read (g z.val) (S z.val) (T z.val) f.val
      map_add' := by
        intro f g
        funext z
        exact read_add _ _ _ _ _
      map_smul' := by
        intro c f
        funext z
        exact read_smul _ _ _ c _ }
  refine ⟨E,fun f z => rfl,step_band _ _ _ ?_⟩
  rintro _ ⟨f,rfl⟩ z hn
  obtain ⟨hf,hc⟩ := hu f.val f.property
  refine ⟨?_,read_degree _ _ _ _ (hdeg z.val z.property) hf⟩
  refine (hit z.val z.property).trans
    (step_lower I site hs _ hn ?_)
  intro i hi
  split
  · rename_i he
    exact tube_eval (S z.val) (T z.val) he (hc i hi)
  · exact hz f.val f.property i hi z.val z.property



end
section
private theorem charges {C K u v W «Z» P Q R H r t d f : ℕ} (hc : r+K ≤ C)
    (hh : H ≤ R) (ht : t ≤ R)
    (hu : u+W+P=C*(R+1)) (hv : v+«Z»+Q=K*(R-H+1))
    (he : d ≤ r*(R+1-t)+v) (hl : u ≤ d + f) :
    H*K+«Z»+t*(C-K)+Q ≤ W+P+f := by
  have hmul := Nat.mul_le_mul_right (R+1-t) (show r ≤ C-K by omega)
  have h₁ := congrArg (fun x => (C-K)*x) (show R+1-t+t=R+1 by omega)
  have h₂ := congrArg (fun x => K*x) (show R-H+1+H=R+1 by omega)
  have h₃ := congrArg (fun x => x*(R+1)) (show C-K+K=C by omega)
  rw [mul_add _ _ t,mul_comm _ t] at h₁
  rw [mul_add _ _ H,mul_comm _ H] at h₂
  rw [add_mul] at h₃
  omega

theorem rank_charge {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ D B L : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (N A M : ℕ) (n : κ → ℕ) (hm : ∀ i∈I,n i≤M) (hd : δ≤D) (hb : 1≤B) (hl : 1≤L) (hf : F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ N)
    (bonus : κ→ι→ℕ) (bill : κ→ℕ)
    (hpay : ∀i∈I, Pay k g S T D B L Γ (site i) (bonus i) (bill i))
    (hit : ∀z∈Γ,A≤∑i∈I,if (g z).eval (site i)=value i then n i else bonus i z)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ G : Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) :
    altitude N F * Fintype.card (Col (D-δ) (B-1) (L-1)) +
      N * (∑ e : Col (D-δ) (B-1) (L-1), (e.val.1.1 + e.val.1.2)) +
      A * (Fintype.card (Col D B L)-Fintype.card (Col (D-δ) (B-1) (L-1))) +
      (∑ i∈I,∑ e : Col (D-δ) (B-1) (L-1), (n i-μ i-wt (B-1) e.val)) ≤
      N * (∑ e : Col D B L, (e.val.1.1 + e.val.1.2)) +
      (∑ i∈I, ∑ e : Col D B L, (n i-wt B e.val)) + (∑i∈I,bill i) := by
  let R := N*D+altitude N F+I.card*M+A
  have hD : N*(D-δ) ≤ N*D := Nat.mul_le_mul_left N (Nat.sub_le D δ)
  obtain ⟨U,hU,hu,du⟩ := sections I site value hs D B L N M R n hm (by unfold R; omega)
  obtain ⟨U',hU',hu',du'⟩ := sections I site value hs (D-δ) (B-1) (L-1) N M
    (R-altitude N F) (fun i => n i-μ i)
    (fun i hi => (Nat.sub_le _ _).trans (hm i hi)) (by unfold R; omega)
  letI : Module.Finite k U := hU
  letI : Module.Finite k U' := hU'
  have hw := (size_iff F δ 1 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨Δ,hΔ,hc,hdet⟩ := rows_pick Γ g S T F δ D B L hd hb hl hf hw hv
  obtain ⟨W,he,hf',hz⟩ := Cost.all I (fun i f => ∀z∈Γ,
    (px-pc (site i))^(bonus i z) ∣ read (g z) (S z) (T z) (D:=D) (B:=B) (L:=L) f)
    bill hpay U hU
  letI : Module.Finite k W := Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)
  obtain ⟨E,hE,himage⟩ := charge_image Δ g S T I site value D B L N A R n hs
    (fun z hz => hdeg z (hΔ hz)) bonus (fun z hz => hit z (hΔ hz))
    (by unfold R; omega) W (fun f hf => (hu f).mp (he hf))
      (fun f hf i hi z h => hz f hf i hi z (hΔ h))
  have hker := step_kernel (n:=n) hd hb hl hf hδ hV hS hT hμ (show N*D+altitude N F ≤ R by
    unfold R; omega) (fun f hf => (hu f).mp (he hf)) hu' E (by
      intro f he
      apply hvan _ (pack_support _)
      apply hdet
      intro z hz
      exact (hE f ⟨z,hz⟩).symm.trans (congrFun he ⟨z,hz⟩))
  refine charges hc (by unfold R; omega) (by unfold R; omega) du du' ?_ hf'
  rw [← LinearMap.finrank_range_add_finrank_ker E]
  exact Nat.add_le_add himage hker


end
end Aster71.Plane.Cramer.Extra
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem Firm.extra_window [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀ i, MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B))
    (Δ : Finset k) (hΔ : Δ⊆Γ)
    (D b L a M : ℕ) (n : α→ℕ)
    (hm : ∀ i∈I, n i≤M)
    (hd : δ≤D) (hb : 1≤b) (hl : 1≤L) (h₁ : b-1≤D-δ) (h₂ : b≤D)
    (hcap : 2*(2*194310)^2*(D+b*δ+2*δ*(L+b))<Δ.card)
    (bonus : α→k→ℕ) (bill : α→ℕ)
    (hpay : ∀i∈I, Extra.Pay k g S T D b L Δ (site i) (bonus i) (bill i))
    (hit : ∀z∈Δ,a≤∑i∈I,if (g z).eval (site i)=value i then n i else bonus i z) :
    altitude 132162 (law A B) * Aster71.Plane.Cramer.cells (D-δ) (b-1) (L-1) +
      132162 * Cramer.degrees (D-δ) (b-1) (L-1) +
      a * (Aster71.Plane.Cramer.cells D b L - Aster71.Plane.Cramer.cells (D-δ) (b-1) (L-1)) +
      (∑ i∈I, toll (D-δ) (b-1) (L-1) (n i-μ i)) ≤
      132162 * Cramer.degrees D b L + (∑i∈I,toll D b L (n i)) + ∑i∈I,bill i := by
  obtain ⟨q,_⟩ := h.sieve_data hδ hμ
  have hv := Cramer.mixed_force h.size
    (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z (hΔ hz))) h.sites
    (h.inj.mono fun _ hz => hΔ hz) (fun z hz => h.degrees z (hΔ hz)) S T A B δ h.num.2 h.den.2
    (by omega) (by omega) (fun z hz => h.equation z (hΔ hz)) (fun z hz => h.reg z (hΔ hz))
    h.live h.reduced D b L hcap
  have he := Extra.rank_charge Δ g S T (law A B) δ D b L I site value μ 132162 a M n hm
    hd hb hl q.ne q.weight q.velocity q.fst q.snd q.upper q.inj
    (fun z hz => h.degrees z (hΔ hz)) bonus bill hpay hit (fun z hz => q.zero z (hΔ hz)) hv
  simp only [card_formula D b L h₂,card_formula _ _ (L-1) h₁,weight_formula D b L h₂,
    weight_formula _ _ (L-1) h₁,price_formula D b L _ h₂,price_formula _ _ (L-1) _ h₁] at he
  exact he

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Fourth
open Finset Directions
open QuadTaylor.Euler.Tensor.Fine (cost)
open scoped Classical
variable {κ ι : Type} {Γ Δ : Finset ι} {I : Finset κ} {hit : ι→Finset κ}
    {μ J : κ→ℕ} {t : κ→Bool} {H h s w : ℕ} {good : ι→κ→Prop}
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
structure Plan where
  D : ℕ
  B : ℕ
  L : ℕ
  n : ℕ
  l : ℕ
  gain : ℕ
  q : ℕ

variable (p : Plan)
def Plan.Valid :=
  4≤p.D ∧ 1≤p.B ∧ 1≤p.L ∧ p.B-1≤p.D-4 ∧ p.B≤p.D ∧
    p.D+p.B*4+2*4*(p.L+p.B)≤121500 ∧ p.q≤132162
instance : Decidable p.Valid := by unfold Plan.Valid; infer_instance

def Plan.bill (j : ℕ) := if 2≤j then cost p.B p.L p.q else 0
def Plan.reward (u j : ℕ) :=
  if j=0 then (if 4≤u then p.gain else 0) else if j=1 then 0 else p.q
def Plan.loss (u j : ℕ) :=
  if j=0 then (if 4≤u then 2200*p.gain else 0) else if j=1 then 35*p.l else 35*p.q
def Plan.target (u j high low : ℕ) :=
  p.n + p.reward u j - p.l*(high-low)

def Plan.inside := cells (p.D-4) (p.B-1) (p.L-1)
def Plan.gap := cells p.D p.B p.L - p.inside
def Plan.input (m u : ℕ) := toll (p.D-4) (p.B-1) (p.L-1) (m-u)
def Plan.output (m j : ℕ) := toll p.D p.B p.L m + p.bill j
def Plan.left := 132162 * degrees (p.D-4) (p.B-1) (p.L-1)
def Plan.right := 132162 * degrees p.D p.B p.L

def debt (j high low : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] :=
  if P then high else if j=1 ∧ ¬Q then low-1 else low

def Safe (I : Finset κ) (Δ : Finset ι) (hit : ι→Finset κ) (J : κ→ℕ)
    (good : ι→κ→Prop) (high low : κ→ℕ) (h : ℕ) : Prop :=
  (∀i∈I,low i≤high i) ∧
    ∀z∈Δ, (∑i∈I,debt (J i) (high i) (low i) (i∈hit z) (good z i))≤h

def Window (I : Finset κ) (μ J high low : κ→ℕ) (H h : ℕ) (p : Plan) :=
  let m := fun i => p.target (μ i) (J i) (high i) (low i)
  ∃a:ℕ,
    100000*(p.n*178305+(∑i∈I,p.reward (μ i) (J i))+p.l*(∑i∈I,low i)) ≤
      100000*(a+p.l*h)+ (∑i∈I,p.loss (μ i) (J i)) + 100000 ∧
    H*p.inside+p.left+a*p.gap+(∑i∈I,p.input (m i) (μ i)) ≤
      p.right+(∑i∈I,p.output (m i) (J i))

structure Budget (I : Finset κ) (Δ : Finset ι) (hit : ι→Finset κ) (μ J : κ→ℕ)
    (good : ι→κ→Prop) (H : ℕ) : Prop where
  card : I.card≤262144
  max : ∀i∈I,μ i≤5
  use : ∀p:Plan,p.Valid → ∀high low:κ→ℕ,∀h:ℕ,Safe I Δ hit J good high low h →
    Window I μ J high low H h p

end Aster71.Plane.Cramer.Fourth
end
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}
section
variable {D:K[X][X]} {d ρ:ℕ}
open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
variable (s:Slice I site val μ H P Q U Γ J «Y») (t:Trimmed I site μ H 2 ρ P Q D)
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
include s t

theorem Slice.at_three {i:κ} (hi:i∈I) (hi3:μ i=3)
    (hd:(D.coeff 2).eval (site i)≠0) :
    (P.coeff 3).eval (site i)≠0 ∨ (Q.coeff 3).eval (site i)≠0 := by
  by_contra! hh
  let x:=«X»-C (site i)
  have hp:x∣P.coeff 3:=dvd_iff_isRoot.mpr hh.1
  have hq:x∣Q.coeff 3:=dvd_iff_isRoot.mpr hh.2
  have hp':x∣(taylor (C (val i)) P).coeff 2:=by
    have hh:=s.p.loc i hi 2
    rw [hi3,show first_fee 2 3=1 by decide,pow_one] at hh
    exact hh
  have hq':x∣(taylor (C (val i)) Q).coeff 2:=by
    have hh:=s.q.loc i hi 2
    rw [hi3,show first_fee 2 3=1 by decide,pow_one] at hh
    exact hh
  have hr:x^2∣(taylor (C (val i)) (gap P Q)).coeff 2 := by
    rw [gap,map_sub,taylor_mul,taylor_mul,taylor_C,taylor_C,coeff_sub,coeff_C_mul,coeff_C_mul,pow_two]
    exact dvd_sub (mul_dvd_mul hp hq') (mul_dvd_mul hq hp')
  rw [t.eq,taylor_mul,taylor_C,coeff_C_mul] at hr
  have hx:=levy_cancel (m:=2) (μ:=fun i=>pulse 2 (μ i)) s.hs hi hr
  rw [hi3,show 2-pulse 2 3=1 by decide,pow_one,←t.deg,coeff_taylor_natDegree] at hx
  rw [←t.deg,coeff_natDegree] at hd
  exact hd (dvd_iff_isRoot.mp hx)

theorem Slice.branch {i:κ} (hi:i∈I) (hm:3 ≤ μ i) {n:ℕ}
    (hP:G∣P) (hQ:G∣Q) (hD:G∣D) (hG:G.natDegree=n+1)
    (hd:(D.coeff 2).eval (site i)≠0) (hg:g.eval (site i)=val i) :
    «X»-C (site i)∣(guide G n).eval g := by
  by_cases hh:μ i=3
  · have hL (P:K[X][X]) (h:Beam I site val μ H P) (j:ℕ) (hj:j<3) :
        «X»-C (site i)∣(taylor (C (val i)) P).coeff j := by
      apply (dvd_pow_self _ (by rw [hh];unfold first_fee;split_ifs <;> omega : first_fee j (μ i)≠0)).trans
      exact h.loc i hi j
    rcases s.at_three t hi hh hd with hp|hq
    · exact tap s.dp hP hG hg hp (hL _ s.p)
    exact tap s.dq hQ hG hg hq (hL _ s.q)
  have hu:=s.full.max i hi
  refine tap t.deg hD hG hg hd ?_
  intro j hj
  exact (dvd_pow_self _ (by unfold pulse first_fee;split_ifs <;> omega :
    pulse j (μ i)-pulse 2 (μ i) ≠ 0)).trans (s.reserve t hi j)


end
section
open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
section
variable (s:Slice I site val μ H P Q U Γ J «Y»)
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
include s

theorem Slice.double (hd:(gap P Q).natDegree=2) : False := by
  obtain ⟨D,ρ,t⟩ := s.extract hd
  obtain ⟨G,hG,hpos,hP,hQ,hgap⟩ := s.unit
  have hD := t.transfer hG hpos hgap
  have hg:=natDegree_le_of_dvd hD t.ne
  rw [t.deg] at hg
  obtain ⟨n,hg'⟩:=Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hc:=s.hc (n+1) (by omega) (by omega)
  obtain ⟨Λ,hΛ,h₁,hne⟩ := trim_roots s.hy t.ne
  obtain ⟨Δ,hΔ,h₂,hv⟩ := trim_roots (s.hy.mono (fun _ hi=>hΛ hi)) (guide_ne hg' hc)
  have hsub:Δ⊆Γ:=hΔ.trans hΛ
  have hvd:=(guide_degree hg')
  have hdd:=t.deg
  have hw:=s.bounds Δ hsub (by omega)
  refine hw.two (r:=ρ) t.high (fun z hz=>s.pay z (hsub hz))
    (fun z hz=>s.collect t z (hsub hz) (hne z (hΔ hz))) ?_
  intro z hz
  let R:=(J z).filter fun i=>3 ≤ μ i
  have hr:R⊆I:=Subset.trans (filter_subset ..) (hw.sub z hz)
  have hr' : D.coeff 2≠0 := by rw [←t.deg,coeff_natDegree];exact leadingCoeff_ne_zero.mpr t.ne
  have hs:(∑_i∈R,(1:ℕ)) ≤ (D.coeff 2 * (guide G n).eval («Y» z)).natDegree := by
    refine sum_order (s.hs.mono hr) (mul_ne_zero hr' (hv z hz)) ?_
    intro i hi
    rw [pow_one]
    by_cases hh:(D.coeff 2).eval (site i)=0
    · exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr hh) _
    have hk:=mem_filter.mp hi
    exact dvd_mul_of_dvd_right (s.branch t (hr hi) hk.2 hP hQ hD hg' hh (s.hit z (hsub hz) i hk.1)) _
  rw [sum_const,smul_eq_mul,mul_one] at hs
  have hl := t.wt 2 hr'
  have ht := guide_bound t.ne t.deg t.wt hD hg' (s.degree z (hsub hz))
  change R.card ≤ _
  have := hs.trans (natDegree_mul_le ..)
  omega

theorem Slice.linear : (gap P Q).natDegree=1 := by
  have :=s.gap_pos
  have :=s.le
  by_contra hh
  exact s.double (by omega)

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
def wing (P Q:K[X][X]) := crossAt P Q 1 2+3*crossAt P Q 3 0

theorem show_three (hp:P.natDegree=3) : P=C (P.coeff 0)+C (P.coeff 1)*«X»+
    C (P.coeff 2)*«X»^2+C (P.coeff 3)*«X»^3 := by
  have he:=as_sum_range_C_mul_X_pow' P (by omega:P.natDegree<4)
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,
    zero_add,mul_one] using he

theorem shift_cubic (hp:P.natDegree=3) (z:K[X]) :
    (taylor z P).coeff 0=P.coeff 0+P.coeff 1*z+P.coeff 2*z^2+P.coeff 3*z^3 := by
  rw [taylor_coeff_zero]
  conv => lhs; arg 2; rw [show_three hp]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C]

theorem shift_linear (hp:P.natDegree=3) (z:K[X]) :
    (taylor z P).coeff 1=P.coeff 1+2*P.coeff 2*z+3*P.coeff 3*z^2 := by
  rw [taylor_coeff_one]
  have he:=congrArg (fun A:K[X][X]=>A.derivative.eval z) (show_three hp)
  simp only [derivative_add,derivative_C,derivative_C_mul,derivative_X,
    derivative_X_pow,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_zero,eval_one,
    eval_natCast] at he
  rw [he]
  norm_num
  ring

theorem wing_shift (hp:P.natDegree=3) (hq:Q.natDegree=3) (z:K[X]) :
    wing (taylor z P) (taylor z Q) = wing P Q := by
  unfold wing crossAt
  rw [shift_top hp.le,shift_top hq.le,eye_poly hp,eye_poly hq,shift_linear hp,shift_linear hq,
    shift_cubic hp,shift_cubic hq,eye,eye]
  ring

end
section
variable (s:Slice I site val μ H P Q U Γ J «Y»)
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
include s

theorem Slice.wing_cost (hh:wing P Q≠0) :
    5*132162+(∑i∈I,min (first_fee 3 (μ i)+first_fee 0 (μ i))
      (first_fee 1 (μ i)+first_fee 2 (μ i))) ≤ 2*H := by
  have hh':(wing P Q).natDegree + 5*132162  ≤  2*H := by
    have h₁:=s.p.high s.q (by decide:1 ≤ 3) (by decide:2 ≤ 3)
    have h₂:=s.p.high s.q (by decide:3 ≤ 3) (by decide:0 ≤ 3)
    have hz:(3:K[X]).natDegree=0:=by rw [←map_ofNat C 3,natDegree_C]
    have he:=natDegree_add_le (crossAt P Q 1 2) (3*crossAt P Q 3 0)
    have he':=natDegree_mul_le (p:=3) (q:=crossAt P Q 3 0)
    unfold wing
    omega
  rw [Nat.add_comm]
  refine le_trans (Nat.add_le_add_right (sum_order s.hs hh ?_) _) hh'
  intro i hi
  rw [←wing_shift s.dp s.dq (C (val i)),wing]
  exact dvd_add ((pow_dvd_pow _ (min_le_right ..)).trans (s.p.local_cross s.q hi 1 2))
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ (min_le_left ..)).trans (s.p.local_cross s.q hi 3 0)) _)

theorem Slice.vanish : wing P Q=0 := by
  by_contra hh
  obtain ⟨D,ρ,t⟩:=s.extract s.linear
  obtain ⟨Δ,hΔ,hc,he⟩:=trim_roots s.hy t.ne
  have hd := t.deg
  have hu:=s.bounds Δ hΔ (by omega)
  exact hu.wedge (r:=ρ) t.high (s.wing_cost hh)
    (fun z hz=>s.linear_high t rfl z (hΔ hz) (he z hz))


end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
section
theorem line_eq (hd:G.natDegree=1) : G=C (G.coeff 0)+C (G.coeff 1)*«X» := by
  have he:=as_sum_range_C_mul_X_pow' G (by omega:G.natDegree<2)
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,
    zero_add,mul_one] using he

theorem line_cop (hd:G.natDegree=1) (hg:Irreducible G) :
    IsRelPrime (G.coeff 1) (G.coeff 0) := by
  intro w hw hv
  apply hg.isPrimitive (by omega) w
  rw [C_dvd_iff_dvd_coeff]
  rintro (_|_|i)
  · exact hv
  · exact hw
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact dvd_zero _

theorem cubic_root (hd:G.natDegree=1) (hp:P.natDegree=3) (hh:G∣P) :
    let v:=G.coeff 1
    let u:=G.coeff 0
    v^3*P.coeff 0 - v^2*u*P.coeff 1 + v*u^2*P.coeff 2 - u^3*P.coeff 3=0 := by
  dsimp only
  have hn:P≠0:=ne_zero_of_natDegree_gt (by omega:0<P.natDegree)
  obtain ⟨W,hw⟩:=hh
  rw [hw] at hn hp ⊢
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hd] at hp
  have he : G*W=C (G.coeff 0)*W+C (G.coeff 1)*(«X»*W) := by
    conv => lhs;arg 1;rw [line_eq hd]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,
    coeff_eq_zero_of_natDegree_lt (p:=W) (by omega:W.natDegree<3)]
  ring

theorem line_align (hd:G.natDegree=1) (hf:(gap P Q).natDegree=1) (hh:G∣gap P Q) :
    G.coeff 1*crossAt P Q 3 0 = G.coeff 0*crossAt P Q 3 1 := by
  rw [←coeff_gap,←coeff_gap]
  have hn:gap P Q≠0:=ne_zero_of_natDegree_gt (by omega:0<(gap P Q).natDegree)
  obtain ⟨W,hw⟩:=hh
  rw [hw] at hn hf ⊢
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hd] at hf
  rw [eq_C_of_natDegree_eq_zero (by omega:W.natDegree=0),mul_comm G,
    coeff_C_mul,coeff_C_mul]
  ring

theorem line_link (hd:G.natDegree=1) (hp:P.natDegree=3) (hq:Q.natDegree=3)
    (hP:G∣P) (hQ:G∣Q) (hf:(gap P Q).natDegree=1) (hw:wing P Q=0) :
    (G.coeff 1)^3*crossAt P Q 1 0=2*(G.coeff 0)^3*crossAt P Q 3 1 := by
  have ha:=line_align hd hf (dvd_sub (dvd_mul_of_dvd_right hQ _) (dvd_mul_of_dvd_right hP _))
  have h₁:=cubic_root hd hp hP
  have h₂:=cubic_root hd hq hQ
  unfold wing at hw
  unfold crossAt at hw ha ⊢
  linear_combination P.coeff 1 * h₂ - Q.coeff 1 * h₁ -
    G.coeff 1*(G.coeff 0)^2 * hw + 3*(G.coeff 0)^2 * ha


end
section
theorem gap_shift (hp:P.natDegree=3) (hq:Q.natDegree=3) (z:K[X]) :
    gap (taylor z P) (taylor z Q)=taylor z (gap P Q) := by
  rw [gap,gap,shift_top hp.le,shift_top hq.le,map_sub,taylor_mul,taylor_mul,taylor_C,taylor_C]

theorem line_slide (hd:G.natDegree=1) (hp:P.natDegree=3) (hq:Q.natDegree=3)
    (hP:G∣P) (hQ:G∣Q) (hf:(gap P Q).natDegree=1) (hw:wing P Q=0)
    {R:K[X]} (he:crossAt P Q 3 1=(G.coeff 1)^3*R) (z:K[X]) :
    crossAt (taylor z P) (taylor z Q) 1 0=2*((taylor z G).coeff 0)^3*R := by
  have u : (taylor z G).coeff 1=G.coeff 1 := by
    rw [←hd,coeff_taylor_natDegree,coeff_natDegree]
  have hh : crossAt (taylor z P) (taylor z Q) 3 1=crossAt P Q 3 1 := by
    rw [←coeff_gap,←coeff_gap,gap_shift hp hq,←hf,coeff_taylor_natDegree,coeff_natDegree]
  have hv:G.coeff 1≠0:=by
    rw [←hd,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega:0<G.natDegree))
  have hl:=line_link (G:=taylor z G) (P:=taylor z P) (Q:=taylor z Q)
    (by rw [natDegree_taylor,hd]) (by rw [natDegree_taylor,hp]) (by rw [natDegree_taylor,hq])
    (by obtain ⟨V,hV⟩:=hP;exact ⟨taylor z V,by rw [hV,taylor_mul]⟩)
    (by obtain ⟨V,hV⟩:=hQ;exact ⟨taylor z V,by rw [hV,taylor_mul]⟩)
    (by rw [gap_shift hp hq,natDegree_taylor,hf]) (by rw [wing_shift hp hq,hw])
  rw [u,hh,he] at hl
  apply mul_left_cancel₀ (pow_ne_zero 3 hv)
  rw [hl]
  ring

theorem slide_factor (hd:G.natDegree=1) (hg:Irreducible G)
    (hp:P.natDegree=3) (hq:Q.natDegree=3) (hP:G∣P) (hQ:G∣Q)
    (hf:(gap P Q).natDegree=1) (hw:wing P Q=0) (hc:(2:K)≠0) :
    ∃R:K[X], R≠0 ∧ crossAt P Q 3 1=(G.coeff 1)^3*R ∧
      ∀z:K[X],crossAt (taylor z P) (taylor z Q) 1 0=2*((taylor z G).coeff 0)^3*R := by
  have he := line_link hd hp hq hP hQ hf hw
  have hm : (G.coeff 1)^3∣crossAt P Q 3 1 := by
    have h : IsRelPrime ((G.coeff 1)^3) ((G.coeff 0)^3):= (line_cop hd hg).pow_left.pow_right
    apply h.dvd_of_dvd_mul_left
    have hu:IsUnit (2:K[X]):=by rw [←map_ofNat C 2];exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    have hh:IsRelPrime ((G.coeff 1)^3) (2:K[X]):=fun _ _ hz=>isUnit_of_dvd_unit hz hu
    apply hh.dvd_of_dvd_mul_left
    rw [←mul_assoc,←he]
    exact dvd_mul_right ..
  obtain ⟨R,hR⟩:=hm
  refine ⟨R,?_,hR,line_slide hd hp hq hP hQ hf hw hR⟩
  have hv:crossAt P Q 3 1≠0:=by
    rw [←coeff_gap,←hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega:0<(gap P Q).natDegree))
  rw [hR] at hv
  exact right_ne_zero_of_mul hv


end
end
section
variable {R:K[X]}
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
structure Axis (P Q G:K[X][X]) (R:K[X]) : Prop where
  irr : Irreducible G
  line : G.natDegree=1
  hP : G∣P
  hQ : G∣Q
  live : R≠0
  top : crossAt P Q 3 1=(G.coeff 1)^3*R
  wave : ∀z:K[X],crossAt (taylor z P) (taylor z Q) 1 0=2*((taylor z G).coeff 0)^3*R

theorem Axis.main (a:Axis P Q G R) : G.coeff 1≠0 := by
  rw [←a.line,coeff_natDegree];exact leadingCoeff_ne_zero.mpr a.irr.ne_zero

theorem Axis.bottom (a:Axis P Q G R) : crossAt P Q 1 0=2*(G.coeff 0)^3*R := by
  simpa only [taylor_zero] using a.wave 0


variable (s:Slice I site val μ H P Q U Γ J «Y»)
include s
theorem Slice.char : (2:K)≠0 := by
  simpa using s.hc 2 (by decide) (by decide)

theorem Slice.axis : ∃G:K[X][X],∃R:K[X],Axis P Q G R := by
  obtain ⟨G,hG,hd,hP,hQ,hg⟩:=s.unit
  have hl:G.natDegree=1 := by
    have ht:=natDegree_le_of_dvd hg s.ne
    rw [s.linear] at ht
    omega
  obtain ⟨R,hr,hv,hw⟩:=slide_factor hl hG s.dp s.dq hP hQ s.linear s.vanish s.char
  exact ⟨G,R,hG,hl,hP,hQ,hr,hv,hw⟩

variable (a:Axis P Q G R)
include a

theorem Slice.height : ∃h:ℕ, weighted G 132162 (1*132162+h) ∧
    6*132162+3*h+R.natDegree ≤ 2*H := by
  have ht:=s.p.high s.q (by decide:3 ≤ 3) (by decide:1 ≤ 3)
  rw [a.top,natDegree_mul (pow_ne_zero _ a.main) a.live,natDegree_pow] at ht
  have hb:(G.coeff 0).natDegree ≤ 132162 ∨ 3*132162+3*(G.coeff 0).natDegree+R.natDegree ≤ 2*H := by
    by_cases he:G.coeff 0=0
    · exact .inl (by rw [he,natDegree_zero];omega)
    have hh:=s.p.high s.q (by decide:1 ≤ 3) (by decide:0 ≤ 3)
    have hn:(2:K[X])≠0:=by rw [←map_ofNat C 2];exact C_ne_zero.mpr s.char
    rw [a.bottom,natDegree_mul (mul_ne_zero hn (pow_ne_zero _ he)) a.live,
      natDegree_mul hn (pow_ne_zero _ he),natDegree_pow,←map_ofNat C 2,natDegree_C] at hh
    exact .inr (by omega)
  refine ⟨max (G.coeff 1).natDegree ((G.coeff 0).natDegree-132162),?_,by omega⟩
  intro j hj
  have hv:=le_natDegree_of_ne_zero hj
  rw [a.line] at hv
  interval_cases j <;> omega


end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
theorem van_order (hh:((taylor (C r) G).coeff 0).eval α=0) :
    Koala29.Contact.Syl.ordinary (moved α r G) 1 := by
  intro j
  by_cases hj:j=0
  · subst j
    rw [show 1-0=1 by decide,pow_one,moved_def]
    have he:=map_taylor G (C r) (taylorAlgHom α).toRingHom
    have hr:(taylorAlgHom α).toRingHom (C r)=C r:=taylor_C α r
    rw [hr] at he
    rw [←he,coeff_map]
    change «X» ∣ taylor α _
    rwa [X_dvd_iff,taylor_coeff_zero]
  rw [show 1-j=0 by omega,pow_zero]
  exact one_dvd _

theorem span_order (hG:G.natDegree=1) (hP:P.natDegree=3) (hU:U.natDegree=5)
    (hd:G∣P) (hh:((taylor (C r) G).coeff 0).eval α=0)
    (he:0<m → Koala29.Contact.Syl.ordinary (C «X»*moved α r U-«X»*moved α r P) (m-1+2)) :
    («X»-C α)^m∣resultant G U 1 5 := by
  by_cases hm:m=0
  · rw [hm,pow_zero];exact one_dvd _
  have hn:P≠0:=ne_zero_of_natDegree_gt (by omega:0<P.natDegree)
  obtain ⟨W,hw⟩:=hd
  rw [hw] at hn hP
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hG] at hP
  have hd' : (-«X»*moved α r W).natDegree+1 ≤ 5 := by
    have hl:=natDegree_mul_le (p:=-«X») (q:=moved α r W)
    rw [natDegree_neg,natDegree_X,moved_natDegree] at hl
    omega
  have ha:=order_resultant (q:=5) (by decide:1 ≤ 1) (van_order hh) (he (by omega))
  have hx : C «X»*moved α r U-«X»*moved α r P =
      C «X»*moved α r U+moved α r G*(-«X»*moved α r W) := by
    rw [hw,map_mul];ring
  rw [hx,resultant_add_mul_right _ _ _ _ _ hd' (by rw [moved_natDegree,hG]),
      resultant_C_mul_right,pow_one] at ha
  have hb:=moved_resultant (R:=G) α r hU.le
  rw [hG] at hb
  rw [hb,show 1*(m-1+2)=1+m by omega,pow_add,pow_one] at ha
  exact uncenter ((mul_dvd_mul_iff_left X_ne_zero).mp ha)


end
section
open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
section
variable {R:K[X]}
variable (s:Slice I site val μ H P Q U Γ J «Y») (a:Axis P Q G R)
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
include s a

theorem Slice.regular {i:κ} (hi:i∈I)
    (hh:((taylor (C (val i)) G).coeff 0).eval (site i)=0) :
    («X»-C (site i))^(pulse 1 (μ i))∣R := by
  have hv:(G.coeff 1).eval (site i)≠0 := by
    intro hz
    have hu:(G.coeff 0).eval (site i)=0 := by
      rw [taylor_coeff_zero] at hh
      have he:=congrArg (fun p:K[X][X]=>p.eval (C (val i))) (line_eq a.line)
      rw [he,eval_add,eval_mul,eval_X,eval_C,eval_C,eval_add,eval_mul,hz,zero_mul,add_zero] at hh
      exact hh
    exact (prime_X_sub_C _).not_unit ((line_cop a.line a.irr) (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hu))
  have hu:IsRelPrime («X»-C (site i)) (G.coeff 1) :=
    (prime_X_sub_C _).irreducible.isRelPrime_iff_not_dvd.mpr (fun h=>hv (dvd_iff_isRoot.mp h))
  have hc:=s.loc hi 1
  rw [←s.linear,coeff_taylor_natDegree,leadingCoeff,s.linear,coeff_gap,a.top] at hc
  exact hu.pow_left.pow_right.dvd_of_dvd_mul_left hc

theorem Slice.singular {i:κ} (hi:i∈I)
    (hh:((taylor (C (val i)) G).coeff 0).eval (site i)≠0) :
    («X»-C (site i))^(first_fee 1 (μ i)+first_fee 0 (μ i))∣R := by
  have hc:=s.p.local_cross s.q hi 1 0
  rw [a.wave] at hc
  have hu:IsRelPrime («X»-C (site i)) (2*((taylor (C (val i)) G).coeff 0)^3) := by
    apply (prime_X_sub_C _).irreducible.isRelPrime_iff_not_dvd.mpr
    intro hh'
    have he:=dvd_iff_isRoot.mp hh'
    rw [IsRoot,eval_mul,eval_pow,eval_ofNat] at he
    exact mul_ne_zero s.char (pow_ne_zero _ hh) he
  exact hu.pow_left.dvd_of_dvd_mul_left hc

theorem Slice.single {i:κ} (hi:i∈I) :
    («X»-C (site i))^((if 3 ≤ μ i then μ i else 0)+3*pulse 1 (μ i))∣
      resultant G U 1 5 * R^3 := by
  by_cases hh:((taylor (C (val i)) G).coeff 0).eval (site i)=0
  · rw [pow_add,mul_comm 3,pow_mul]
    refine mul_dvd_mul ?_ (pow_dvd_pow_of_dvd (s.regular a hi hh) 3)
    exact (pow_dvd_pow _ (by split <;> omega : (if 3 ≤ μ i then μ i else 0) ≤ μ i)).trans
      (span_order a.line s.dp s.du a.hP hh (s.localU i hi))
  have ht:=s.singular a hi hh
  apply dvd_mul_of_dvd_right
  have hx:=pow_dvd_pow_of_dvd ht 3
  rw [←pow_mul] at hx
  have hmax := s.full.max i hi
  exact (pow_dvd_pow _ (by unfold pulse first_fee;split_ifs <;> omega)).trans hx


end
section
variable (s:Slice I site val μ H P Q U Γ J «Y»)
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
include s

theorem Slice.close : False := by
  obtain ⟨G,R,a⟩:=s.axis
  obtain ⟨h,hw,hh⟩:=s.height a
  have he:=Koala29.Contact.resultant_ne_of_factor
    (by rw [a.line];decide : 0<G.natDegree) s.du.le s.rel a.hP
  rw [a.line] at he
  have hu:weighted U 132162 (5*132162+(H-5*132162)) := by
    rw [Nat.add_sub_of_le s.full.low]
    exact s.wu
  have hv:=degree_resultant hw hu
  have hn:=mul_ne_zero he (pow_ne_zero 3 a.live)
  have hd:=sum_order (μ:=fun i=>(if 3 ≤ μ i then μ i else 0)+3*pulse 1 (μ i)) s.hs hn
    (fun i hi=>s.single a hi)
  rw [natDegree_mul he (pow_ne_zero 3 a.live),natDegree_pow] at hd
  have hl:=s.full.low
  apply s.full.law
  unfold pulse at hd
  omega


end
end
end Aster71.Plane.Cramer.Pentagon
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
section
variable [Infinite k] [CharP k 2130706433] {μ:α→ℕ} {H:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem Pent.High.eliminate (s:Pent.High Γ g S T I site value A B μ H) : False := by
  obtain ⟨Δ,e⟩:=s.slice
  exact e.close


end
section
variable [Infinite k] [CharP k 2130706433] {δ:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem Firm.no_five (h:Firm Γ g S T I site value A B)
    (ha:degreeOf 1 A=5) (hb:degreeOf 1 B=3) : False := by
  obtain ⟨μ,s⟩:=h.pent_high ha hb
  exact s.eliminate

theorem Firm.lower_gap (h:Firm Γ g S T I site value A B)
    (hδ:δ=max (degreeOf 1 A) (degreeOf 1 B+1)) (he:degreeOf 1 B+2 ≤ δ) :
    (degreeOf 1 A=6 ∧ degreeOf 1 B=4) ∨ (degreeOf 1 A=7 ∧ degreeOf 1 B=5) := by
  have ht:=h.den_range hδ
  have hu:=(h.range_eight hδ).2
  by_cases h8:δ=8
  · exact (h.no_eight (by omega) (by omega)).elim
  by_cases h5:δ=5
  · exact (h.no_five (by omega) (by omega)).elim
  omega

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Fourth
open Finset Directions
open QuadTaylor.Euler.Tensor.Fine (cost)
open scoped Classical
variable {κ ι : Type} {Γ Δ : Finset ι} {I : Finset κ} {hit : ι→Finset κ}
    {μ J : κ→ℕ} {t : κ→Bool} {H h s w : ℕ} {good : ι→κ→Prop}
section
variable {p : Plan} {high low c : κ→ℕ} {v x : ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
def ample (p : Plan) (v x : ℕ) :=
  100000*p.right+262144*x+100000*p.gap <
    132162*v+100000*p.left+100000*p.gap*(p.n*178305)

def ticket (p : Plan) (x u j a b g : ℕ) :=
  let m := p.target u j a b
  100000*p.output m j+p.gap*p.loss u j ≤
    100000*p.input m u+100000*p.gap*p.reward u j+g+x

instance (p : Plan) (v x : ℕ) : Decidable (ample p v x) := by unfold ample; infer_instance
instance (p : Plan) (x u j a b g : ℕ) : Decidable (ticket p x u j a b g) := by
  unfold ticket;infer_instance

private theorem compare {A D K R C L M O G F e a n : ℕ}
    (hb : 132162*v+C+100000*R*e*h≤100000*K*H+100000*R*e*L)
    (ht : 100000*O+R*F≤100000*M+100000*R*G+C+262144*x)
    (hs : 100000*D+262144*x+100000*R<132162*v+100000*A+100000*R*(n*178305))
    (hw : H*K+A+a*R+M≤D+O)
    (ha : 100000*(n*178305+G+e*L) ≤ 100000*(a+e*h)+F+100000) : False := by
  have h₁ := Nat.mul_le_mul_left 100000 hw
  have h₂ := Nat.mul_le_mul_left R ha
  rw [show 100000*(H*K+A+a*R+M)=100000*K*H+100000*A+100000*R*a+100000*M by ring,
    mul_add 100000 D O] at h₁
  rw [show R*(100000*(n*178305+G+e*L)) =
    100000*R*(n*178305)+100000*R*G+100000*R*e*L by ring,
    show R*(100000*(a+e*h)+F+100000) =
    100000*R*a+100000*R*e*h+R*F+100000*R by ring] at h₂
  omega

theorem Budget.refute (b : Budget I Δ hit μ J good H) (p : Plan) (hp : p.Valid)
    (ht : Safe I Δ hit J good high low h)
    (hx : ample p v x)
    (htk : ∀i∈I,ticket p x (μ i) (J i) (high i) (low i) (c i))
    (hb : 132162*v+(∑i∈I,c i)+100000*p.gap*p.l*h ≤
      100000*p.inside*H+100000*p.gap*p.l*(∑i∈I,low i)) : False := by
  obtain ⟨a,ha,hw⟩ := b.use p hp high low h ht
  have hs := sum_le_sum (s:=I) htk
  simp only [ticket,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hs
  exact compare hb
    (hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right x b.card) _)) hx hw ha

end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
section
structure Tags (I : Finset κ) (μ J : κ→ℕ) (t : κ→Bool) (H s w : ℕ) : Prop where
  eq : 4*132162+s+w+(∑i∈I,center_base (μ i) (t i))=H
  cond : ∀i∈I,J i≠0 → μ i=4 ∧ t i=false

theorem safe_plain {high low : κ→ℕ}
    (hh : ∀i∈I, low i≤high i)
    (hi : ∀z∈Δ,(∑i∈I, if i∈hit z then high i else low i)≤h) :
    Safe I Δ hit J good high low h := by
  refine ⟨hh,fun z hz => le_trans ?_ (hi z hz)⟩
  exact sum_le_sum fun i _ => by unfold debt; split_ifs <;>omega

theorem safe_exposed (c : Tags I μ J t H s w) (hf : Rebate I Δ hit μ J good H w) :
    Safe I Δ hit J good μ (fun i => extra₁ (J i)) (H+w) := by
  constructor
  · intro i hi
    by_cases hj : J i=0
    · simp [extra₁,extra,hj]
    rw [(c.cond i hi hj).1]
    simp only [extra₁,extra]
    split_ifs <;>omega
  intro z hz
  apply le_trans _ (hf z hz)
  refine sum_le_sum fun i _ => ?_
  by_cases ho : J i=1 <;> by_cases hq : good z i <;> simp [debt,extra₁,extra,ho,hq]

theorem safe_cube (c : Tags I μ J t H s w) (hf : Embedded I Δ hit μ t J H w s 3) :
    Safe I Δ hit J good (fun i => μ i-(t i).toNat) (fun i => due 3 (μ i) (t i) (J i))
      (H+w-(132162+s)) := by
  apply safe_plain
  · intro i hi
    by_cases hj : J i=0
    · simp [due,extra₁,extra,hj]
    obtain ⟨hu,ht⟩ := c.cond i hi hj
    simp only [hu,ht,Bool.toNat_false,due,extra₁,extra]
    split_ifs <;>omega
  intro z hz
  have := hf.graph z hz
  omega

theorem safe_short {d:ℕ} (hd : d≤1) (hf : Embedded I Δ hit μ t J H w s d) :
    Safe I Δ hit J good (fun i => μ i-(t i).toNat) (fun i => μ i-(t i).toNat-1)
      (H+w-(132162+s)) := by
  refine safe_plain (fun i _ => Nat.sub_le ..) fun z hz => ?_
  apply le_trans _ (Nat.le_sub_of_add_le' (hf.graph z hz))
  refine sum_le_sum fun i _ => ?_
  unfold due
  split <;>omega

theorem safe_empty : Safe I Δ hit J good (fun _ => 0) (fun _ => 0) 0 :=
  safe_plain (fun _ _ => le_rfl) (by simp)

theorem safe_center (hi : ∀z∈Δ,hit z⊆I)
    (hh : ∀z∈Δ,(∑i∈hit z,(t i).toNat)≤132162+s) :
    Safe I Δ hit J good (fun i => (t i).toNat) (fun _ => 0) (132162+s) := by
  refine safe_plain (fun _ _ => Nat.zero_le _) fun z hz => ?_
  rw [←sum_filter,show I.filter (fun i => i∈hit z) = hit z by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hi z hz h,h⟩⟩]
  exact hh z hz

end
section
def planvisible : Plan := ⟨516,147,11500,364,14,300,8⟩
theorem visible_check (u j : ℕ) (a : Bool) (hu : u≤5)
    (hj : j≠0 → u=4 ∧ a=false) :
    ticket planvisible 1417248573239800000 u j (u) (extra₁ j) (546313625006800000*center_base u a+129592039500000000*(a.toNat*u+extra j)+179487335493200000*extra₁ j) := by
  by_cases hz : j=0
  · subst j;cases a <;> interval_cases u <;> decide +kernel
  obtain ⟨rfl,rfl⟩ := hj hz
  by_cases he : j=1
  · subst j;decide +kernel
  have hh : ticket planvisible 1417248573239800000 4 2 (4) (extra₁ 2) (546313625006800000*center_base 4 false+129592039500000000*(false.toNat*4+extra 2)+179487335493200000*extra₁ 2) := by decide +kernel
  simp only [ticket,Plan.target,Plan.output,Plan.reward,Plan.loss,Plan.bill,due,extra₁,extra,
    if_neg hz,if_neg he,if_pos (show 2≤j by omega),show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide,show (2:ℕ)≤2 by decide,if_true,if_false] at hh ⊢
  exact hh

theorem Budget.no_visible (b : Budget I Δ hit μ J good H) (c : Tags I μ J t H s w)
    (hf : Directions.Exposed I Δ hit μ t J H w s)
    (hr : Rebate I Δ hit μ J good H w) : False := by
  have hs : Safe I Δ hit J good (fun i => (μ i)) (fun i => extra₁ (J i)) (H+w) :=
    safe_exposed c hr
  refine b.refute (v:=2185254500027200000) (x:=1417248573239800000) (c:=fun i => 546313625006800000*center_base (μ i) (t i)+129592039500000000*((t i).toNat*(μ i)+extra (J i))+179487335493200000*extra₁ (J i))
    planvisible Kq hs Kq
    (fun i hi => visible_check _ _ _ (b.max i hi) (c.cond i hi)) ?_
  change 288807605232594806400000+(∑i∈I,(546313625006800000*center_base (μ i) (t i)+129592039500000000*((t i).toNat*(μ i)+extra (J i))+179487335493200000*extra₁ (J i)))+179487335493200000*(H+w) ≤
      855393000000000000*H+179487335493200000*(∑i∈I,extra₁ (J i))
  have hbase := c.eq
  have ht := hf.center
  rw [sum_add_distrib] at ht
  simp only [sum_add_distrib,←mul_sum,sum_const_zero]
  omega

end
section
def planplug : Plan := ⟨1377,344,14499,973,0,0,0⟩
theorem plug_check (u j : ℕ) (a : Bool) (hu : u≤5)
    (hj : j≠0 → u=4 ∧ a=false) :
    ticket planplug 17343851051736800000 u j (0) (0) (5797337516911309122*center_base u a+2898664410454690878*(if a then u-1 else u-2)) := by
  by_cases hz : j=0
  · subst j;cases a <;> interval_cases u <;> decide +kernel
  obtain ⟨rfl,rfl⟩ := hj hz
  by_cases he : j=1
  · subst j;decide +kernel
  have hh : ticket planplug 17343851051736800000 4 2 (0) (0) (5797337516911309122*center_base 4 false+2898664410454690878*(if false then 4-1 else 4-2)) := by decide +kernel
  simp only [ticket,Plan.target,Plan.output,Plan.reward,Plan.loss,Plan.bill,due,extra₁,extra,
    if_neg hz,if_neg he,if_pos (show 2≤j by omega),show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide,show (2:ℕ)≤2 by decide,if_true,if_false] at hh ⊢
  exact hh

theorem Budget.no_plug (b : Budget I Δ hit μ J good H) (c : Tags I μ J t H s w)
    (ht : 132162+(∑i∈I, if t i then μ i-1 else μ i-2) ≤ H+w+s) : False := by
  have hs : Safe I Δ hit J good (fun i => 0) (fun i => 0) (0) :=
    safe_empty
  refine b.refute (v:=26088014478099927366) (x:=17343851051736800000) (c:=fun i => 5797337516911309122*center_base (μ i) (t i)+2898664410454690878*(if (t i) then (μ i)-1 else (μ i)-2))
    planplug Kq hs Kq
    (fun i hi => plug_check _ _ _ (b.max i hi) (c.cond i hi)) ?_
  change 3447844169454642600545292+(∑i∈I,(5797337516911309122*center_base (μ i) (t i)+2898664410454690878*(if (t i) then (μ i)-1 else (μ i)-2)))+0*(0) ≤
      8696001927366000000*H+0*(∑i∈I,0)
  have hbase := c.eq
  simp only [sum_add_distrib,←mul_sum,sum_const_zero]
  omega

end
section
def plannone : Plan := ⟨1525,391,14410,1016,102,375,0⟩
theorem none_check (u : ℕ) (a : Bool) (hu : u≤5) :
    ticket plannone 19396024693223760340 u 0 (a.toNat) (0) (9345349768997280170*center_base u a+1428617253172719830*center_low u a) := by
  cases a <;> interval_cases u <;> decide +kernel

theorem Budget.no_none (b : Budget I Δ hit μ J good H) (hbase : 4*132162+(∑i∈I,center_base (μ i) (t i))+s≤H)
    (ht : 132162+(∑i∈I,center_low (μ i) (t i))≤H+2*s)
    (hi : ∀z∈Δ,hit z⊆I) (hc : ∀z∈Δ,(∑i∈hit z,(t i).toNat)≤132162+s)
    (hz : ∀i∈I,J i=0) : False := by
  have hs : Safe I Δ hit J good (fun i => (t i).toNat) (fun i => 0) (132162+s) :=
    safe_center hi hc
  refine b.refute (v:=32940181657926640510) (x:=19396024693223760340) (c:=fun i => 9345349768997280170*center_base (μ i) (t i)+1428617253172719830*center_low (μ i) (t i))
    plannone Kq hs Kq
    (fun i hi => by rw [hz i hi];exact none_check _ _ (b.max i hi)) ?_
  change 4353440288274900663082620+(∑i∈I,(9345349768997280170*center_base (μ i) (t i)+1428617253172719830*center_low (μ i) (t i)))+5869834671235200000*(132162+s) ≤
      10773967022170000000*H+5869834671235200000*(∑i∈I,0)
  
  simp only [sum_add_distrib,←mul_sum,sum_const_zero]
  omega

end
end
section
variable (p : Plan)
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
def Plan.risk (u j : ℕ) :=
  if j=0 then (if 4≤u then p.gain else 0) else if j=1 then p.l else p.q

def exception (u j : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] : Prop :=
  ¬P ∧ (if j=0 then 4≤u else ¬Q)

def Errors (I : Finset κ) (Δ : Finset ι) (hit : ι→Finset κ) (μ J : κ→ℕ)
    (good : ι→κ→Prop) :=
  ∀i∈I, (Δ.filter fun z => exception (μ i) (J i) (i∈hit z) (good z i)).card ≤
    2*(2*194310)^2*(if J i=0 then 568 else 8)

def spill (p : Plan) (hit : ι→Finset κ) (μ J : κ→ℕ) (good : ι→κ→Prop) (i : κ) (z : ι) :=
  if exception (μ i) (J i) (i∈hit z) (good z i) then p.risk (μ i) (J i) else 0

private theorem weighted {V : Finset ι} {E : ι→Prop} [DecidablePred E] {u j : ℕ}
    (he : (V.filter E).card ≤ 2*(2*194310)^2*(if j=0 then 568 else 8)) :
    100000*(∑z∈V,if E z then p.risk u j else 0) ≤
      (2*(2*194310)^2*26000)*(p.loss u j) := by
  rw [←sum_filter,sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)).trans
  unfold Plan.loss Plan.risk
  split_ifs <;>omega

theorem Errors.keep (he : Errors I Δ hit μ J good) (hs : 45000000000000000≤Δ.card+4) :
    ∃Ω⊆Δ,2*(2*194310)^2*121500<Ω.card ∧ ∀z∈Ω,
      100000*(∑i∈I,spill p hit μ J good i z)≤∑i∈I,p.loss (μ i) (J i) := by
  let c := ∑i∈I,p.loss (μ i) (J i)
  let F := fun z => 100000*(∑i∈I,spill p hit μ J good i z)
  have hs' : (∑z∈Δ,F z)≤(2*(2*194310)^2*26000)*c := by
    dsimp only [F,c]
    rw [←mul_sum,sum_comm,mul_sum,mul_sum]
    exact sum_le_sum fun i hi => weighted p (he i hi)
  let E := Δ.filter fun z => ¬ F z ≤ c
  have hE : E.card≤2*(2*194310)^2*26000 := by
    have hsum : E.card*(c+1)≤(2*(2*194310)^2*26000)*(c+1) := by
      calc
        _ = ∑_z∈E,(c+1) := by simp
        _ ≤ ∑z∈E,F z := sum_le_sum fun z hz => Nat.lt_of_not_ge (mem_filter.mp hz).2
        _ ≤ ∑z∈Δ,F z := sum_le_sum_of_subset (filter_subset ..)
        _ ≤ _ := hs'.trans (Nat.mul_le_mul_left _ (by omega))
    exact Nat.le_of_mul_le_mul_right hsum (by omega)
  let Ω := Δ.filter fun z => F z≤c
  refine ⟨Ω,filter_subset ..,?_,fun z hz => (mem_filter.mp hz).2⟩
  have h : Ω.card+E.card=Δ.card := card_filter_add_card_filter_not _
  omega

end
section
variable (p : Plan) {high low : κ→ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
def Plan.play (j : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] :=
  if 2≤j ∧ ¬P ∧ Q then p.q else 0

private theorem local_bound (u j a b : ℕ) (hb : b≤a)
    (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then p.n else 0)+p.reward u j+p.l*b ≤
      (if P then p.target u j a b else p.play j P Q) +
      p.l*debt j a b P Q + (if exception u j P Q then p.risk u j else 0) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos hp,debt,if_pos hp,if_neg (fun he => he.1 hp : ¬exception u j P Q)]
    have he := Nat.mul_sub p.l a b
    have hm := Nat.mul_le_mul_left p.l hb
    unfold Plan.target
    omega
  by_cases hj : j=1
  · subst j
    have hm := Nat.mul_sub p.l b 1
    rw [mul_one] at hm
    simp only [Plan.reward,Plan.play,Plan.risk,debt,exception,hp,not_false_eq_true,true_and,
      if_true,if_false,show ¬(1:ℕ)=0 by decide,show ¬(2:ℕ)≤1 by decide,false_and]
    split_ifs <;> omega
  by_cases h₀ : j=0
  · subst j
    simp only [Plan.reward,Plan.play,Plan.risk,debt,exception,hp,not_false_eq_true,true_and,
      if_true,if_false,show ¬(0:ℕ)=1 by decide,show ¬(2:ℕ)≤0 by decide,false_and]
    split_ifs <;>omega
  simp only [Plan.reward,Plan.play,Plan.risk,debt,exception,hp,not_false_eq_true,true_and,
    if_true,if_false,hj,h₀,show 2≤j by omega,false_and]
  split_ifs <;>omega

def Plan.claim (I : Finset κ) (μ J low : κ→ℕ) (h : ℕ) :=
  let t := p.n*178305 + (∑i∈I,p.reward (μ i) (J i)) + p.l*(∑i∈I,low i)
  let r := ∑i∈I,p.loss (μ i) (J i)
  (100000*t-r)/100000 - p.l*h

theorem Plan.allow (I : Finset κ) (μ J low : κ→ℕ) (h : ℕ) :
    100000*(p.n*178305+(∑i∈I,p.reward (μ i) (J i))+p.l*(∑i∈I,low i)) ≤
      100000*(p.claim I μ J low h+p.l*h) + (∑i∈I,p.loss (μ i) (J i)) + 100000 := by
  simp only [Plan.claim]
  omega

theorem Safe.hit_claim (hs : Safe I Δ hit J good high low h) (z : ι) (hz : z∈Δ)
    (hi : hit z⊆I) (hf : 178305≤(hit z).card)
    (hr : 100000*(∑i∈I,spill p hit μ J good i z)≤∑i∈I,p.loss (μ i) (J i)) :
    p.claim I μ J low h ≤ ∑i∈I, if i∈hit z then p.target (μ i) (J i) (high i) (low i)
      else p.play (J i) (i∈hit z) (good z i) := by
  have h₁ := sum_le_sum (s:=I) fun i hi =>
    local_bound p (μ i) (J i) _ _ (hs.1 i hi) (i∈hit z) (good z i)
  have ha : I.filter (fun i => i∈hit z) = hit z := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hi h,h⟩⟩
  simp only [sum_add_distrib,←mul_sum] at h₁
  rw [←sum_filter,sum_const,smul_eq_mul,ha] at h₁
  have h₂ := Nat.mul_le_mul_right p.n hf
  have h₃ := Nat.mul_le_mul_left p.l (hs.2 z hz)
  rw [mul_comm (hit z).card] at h₁ h₂
  rw [mul_comm 178305] at h₂
  simp only [Plan.claim]
  unfold spill at hr
  omega

end
end Aster71.Plane.Cramer.Fourth
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
open Cramer.Fourth
variable [Infinite k] [CharP k 2130706433] {J : α→ℕ} {ρ : α→k} {Δ : Finset k}
local notation "mc" => MvPolynomial.C
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
def favored (A : Form k) (J : α→ℕ) (ρ : α→k) (g : k→k[X]) (S T : k→k)
    (site value : α→k) (z : k) (i : α) : Prop :=
  if J i=1 then (g z).eval (site i)-value i=ρ i
  else stable_tag A (site i) (value i) (S z) (T z)

theorem Firm.guard_errors
    (h : Firm Γ g S T I site value A B) (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (p : Survey Γ g I site value A B μ J ρ) (hΔ : Δ⊆Γ) :
    Errors I Δ (fun x => I.filter (fun i => (g x).eval (site i)=value i)) μ J
      (favored A J ρ g S T site value) := by
  intro i hi
  by_cases hj : J i=0
  · by_cases hu : 4≤μ i
    · rw [if_pos hj]
      apply le_trans _ (p.rare i hi hu hj)
      refine card_le_card ?_
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hΔ hx,fun h => he.1 (mem_filter.mpr ⟨hi,h⟩)⟩
    simp [exception,hj,hu]
  rw [if_neg hj]
  by_cases ho : J i=1
  · apply le_trans _ (p.other i hi hj)
    refine card_le_card ?_
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hΔ hx,fun h => he.1 (mem_filter.mpr ⟨hi,h⟩),?_⟩
    simpa only [if_neg hj,favored,if_pos ho] using he.2
  apply le_trans _ (h.bad_tag hδ (p.strong i hi hj).2)
  refine card_le_card ?_
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hΔ hx,?_⟩
  simpa only [if_neg hj,favored,if_neg ho] using he.2

theorem Firm.guard_pay
    (h : Firm Γ g S T I site value A B) (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (p : Survey Γ g I site value A B μ J ρ) (q : Plan) (hq : q.Valid)
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hΔ : Δ⊆Γ) (i : α) (hi : i∈I) :
    let hit := fun z => I.filter fun i => (g z).eval (site i)=value i
    Extra.Pay k g S T q.D q.B q.L Δ (site i)
      (fun z => q.play (J i) (i∈hit z) (favored A J ρ g S T site value z i)) (q.bill (J i)) := by
  intro hit
  by_cases hj : 2≤J i
  · have hv := hμ i hi
    obtain ⟨hu,hs⟩ := p.strong i hi (by omega)
    rw [hu] at hv
    have hp := h.branch_pay hδ hv hs hj q.D q.B q.L q.q hq.2.2.2.2.2.2 Δ
    rw [Plan.bill,if_pos hj]
    refine Extra.Cost.weaken hp le_rfl ?_
    intro f hf z hz
    have he := hf z hz
    unfold Plan.play
    dsimp only
    split
    · rename_i hb
      have h₀ : (g z).eval (site i)≠value i := fun e => hb.2.1 (mem_filter.mpr ⟨hi,e⟩)
      have h₁ := hb.2.2
      rw [favored,if_neg (by omega : J i ≠ 1)] at h₁
      simpa only [mem_filter,hΔ hz,ne_eq,h₀,h₁,not_false_eq_true,and_self,ite_true,true_and] using he
    simp
  simp only [Plan.play,Plan.bill,if_neg hj,hj,false_and,if_false]
  exact Extra.free g S T q.D q.B q.L Δ _

end
section
theorem Firm.quartic_budget
    (h : Firm Γ g S T I site value A B) (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (p : Survey Γ g I site value A B μ J ρ) (hΔ : Δ⊆Γ)
    (hcard : Γ.card≤Δ.card+4)
    (hμ : ∀ i, mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ mc («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B)) :
    Fourth.Budget I Δ (fun x => I.filter (fun i => (g x).eval (site i)=value i)) μ J
      (favored A J ρ g S T site value) (altitude 132162 (law A B)) := by
  have hm := fun i (_:i∈I) => (hμ i).1
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hδ h.sites hm).2
  refine ⟨h.size,hu,?_⟩
  intro q hq high low u hv
  obtain ⟨Ω,hΩ,hN,hf⟩ := (h.guard_errors hδ p hΔ).keep q (h.large.trans hcard)
  let hat := fun i => q.target (μ i) (J i) (high i) (low i)
  let hit := fun z => I.filter fun i => (g z).eval (site i)=value i
  let add := fun i z => q.play (J i) (i∈hit z) (favored A J ρ g S T site value z i)
  let a := q.claim I μ J low u
  have hs : ∀z∈Ω,a≤∑i∈I, if (g z).eval (site i)=value i then hat i else add i z := by
    intro z hz
    have he := hv.hit_claim q z (hΩ hz) (filter_subset ..) (h.hits z (hΔ (hΩ hz))) (hf z hz)
    apply he.trans
    refine sum_le_sum fun i hi => ?_
    change (if i∈hit z then hat i else add i z) ≤ _
    exact le_of_eq (if_congr (by simp [hit,hi]) rfl rfl)
  have hpay := h.guard_pay hδ p q hq hm (hΩ.trans hΔ)
  obtain ⟨hd,hb,hl,h₁,h₂,hlm,hq'⟩ := hq
  have hh := h.extra_window hδ hμ Ω (hΩ.trans hΔ) q.D q.B q.L a (I.sup hat)
    hat (fun i hi => le_sup hi) hd hb hl h₁ h₂
    ((Nat.mul_le_mul_left _ hlm).trans_lt hN) add (fun i => q.bill (J i)) hpay hs
  refine ⟨a,q.allow I μ J low u,?_⟩
  unfold Plan.output
  rw [sum_add_distrib,←add_assoc]
  exact hh

end
end
section
open Cramer.Directions
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem Firm.faint
    (h : Firm Γ g S T I site value A B) (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=3) (p : Survey Γ g I site value A B μ J ρ)
    (hz : ∀i∈I,J i=0)
    (hμ : ∀ i, mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ mc («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B)) : False := by
  have hm := fun i (_:i∈I) => (hμ i).1
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hδ h.sites hm).2
  obtain ⟨hp,hb,_⟩ := h.tensor_caps hδ hB hm
  have h₂ : IsUnit (2 : (Frozen k)[X]) := by
    have h2 : (2 : k) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using Origin.small_cast (k:=k) (i:=2) (by decide) (by decide)
    rw [←C_ofNat (R:=Frozen k) 2,isUnit_C,isUnit_iff_ne_zero]
    simpa only [map_ofNat] using (map_ne_zero_iff (incl k) (incl k).injective).mpr h2
  have h₃ := Origin.places_three k
  obtain ⟨r,q,v,hc⟩ := center_exists hp h₃
  let G := fun z => (g z).map (incl k)
  have hsites : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hu _ hv e => h.sites hu hv ((incl k).injective e)
  have hi : Set.InjOn G ↑Γ := fun _ hx _ hy e =>
    h.inj hx hy (Polynomial.map_injective _ (incl k).injective e)
  have hdeg (a) (ha : a∈Γ) : (G a).natDegree≤132162 :=
    le_trans (natDegree_map_le ..) (h.degrees a ha)
  have hh := hb.balanced hc h₂ h₃ hp hsites G hi hdeg (by
    intro Δ hd hc
    simp only [G,eval_map_apply,(incl k).injective.eq_iff]
    exact ⟨h.size,fun z hz => h.hits z (hd hz),hu,
      h.mixed_variable hδ (fun i _ => (hμ i).2) Δ hd (by omega)⟩)
  obtain ⟨Δ,hd,hc',hh'⟩ := center_test G hi hc.nz r
  refine (h.quartic_budget hδ p hd (by omega) hμ).no_none hh.base hh.low
    (fun z _ => filter_subset ..) (fun z hz => ?_) hz
  have he := center_hits (val:=fun i => incl k (value i)) hsites (hdeg _ (hd hz)) (hh' z hz)
  simpa only [center_width,G,eval_map_apply,(incl k).injective.eq_iff] using he

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Fourth
open Finset Directions
open QuadTaylor.Euler.Tensor.Fine (cost)
open scoped Classical
variable {κ ι : Type} {Γ Δ : Finset ι} {I : Finset κ} {hit : ι→Finset κ}
    {μ J : κ→ℕ} {t : κ→Bool} {H h s w : ℕ} {good : ι→κ→Prop}
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
section
def planline : Plan := ⟨844,222,14748,594,42,0,0⟩
theorem line_check (u j : ℕ) (a : Bool) (hu : u≤5)
    (hj : j≠0 → u=4 ∧ a=false) :
    ticket planline 4714114811869636000 u j (u-a.toNat) (u-a.toNat-1) (1438858365656712000*center_base u a+687818834570088000*(a.toNat*u)+1400598874491600000*(u-a.toNat-1)) := by
  by_cases hz : j=0
  · subst j;cases a <;> interval_cases u <;> decide +kernel
  obtain ⟨rfl,rfl⟩ := hj hz
  by_cases he : j=1
  · subst j;decide +kernel
  have hh : ticket planline 4714114811869636000 4 2 (4-false.toNat) (4-false.toNat-1) (1438858365656712000*center_base 4 false+687818834570088000*(false.toNat*4)+1400598874491600000*(4-false.toNat-1)) := by decide +kernel
  simp only [ticket,Plan.target,Plan.output,Plan.reward,Plan.loss,Plan.bill,due,extra₁,extra,
    if_neg hz,if_neg he,if_pos (show 2≤j by omega),show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide,show (2:ℕ)≤2 by decide,if_true,if_false] at hh ⊢
  exact hh

theorem Budget.no_line (b : Budget I Δ hit μ J good H) (c : Tags I μ J t H s w)
    (ht : (∑i∈I,(t i).toNat*μ i)≤H+4*s)
    {m : ℕ} (hm : m≤1) (hf : Embedded I Δ hit μ t J H w s m) : False := by
  have hs : Safe I Δ hit J good (fun i => (μ i)-(t i).toNat) (fun i => (μ i)-(t i).toNat-1) (H+w-(132162+s)) :=
    safe_short hm hf
  refine b.refute (v:=7156032337118448000) (x:=4714114811869636000) (c:=fun i => 1438858365656712000*center_base (μ i) (t i)+687818834570088000*((t i).toNat*(μ i))+1400598874491600000*((μ i)-(t i).toNat-1))
    planline Kq hs Kq
    (fun i hi => line_check _ _ _ (b.max i hi) (c.cond i hi)) ?_
  change 945755545738248324576000+(∑i∈I,(1438858365656712000*center_base (μ i) (t i)+687818834570088000*((t i).toNat*(μ i))+1400598874491600000*((μ i)-(t i).toNat-1)))+1400598874491600000*(H+w-(132162+s)) ≤
      3527276074718400000*H+1400598874491600000*(∑i∈I,((μ i)-(t i).toNat-1))
  have hbase := c.eq
  simp only [sum_add_distrib,←mul_sum,sum_const_zero]
  omega

end
section
def plancube : Plan := ⟨727,195,13900,494,14,238,176⟩
theorem cube_check (u j : ℕ) (a : Bool) (hu : u≤5)
    (hj : j≠0 → u=4 ∧ a=false) :
    ticket plancube 4047460622161750000 u j (u-a.toNat) (due 3 u a j) (1287172877847155000*center_base u a+411580404184950000*(a.toNat*u)+663528782967895000*due 3 u a j) := by
  by_cases hz : j=0
  · subst j;cases a <;> interval_cases u <;> decide +kernel
  obtain ⟨rfl,rfl⟩ := hj hz
  by_cases he : j=1
  · subst j;decide +kernel
  have hh : ticket plancube 4047460622161750000 4 2 (4-false.toNat) (due 3 4 false 2) (1287172877847155000*center_base 4 false+411580404184950000*(false.toNat*4)+663528782967895000*due 3 4 false 2) := by decide +kernel
  simp only [ticket,Plan.target,Plan.output,Plan.reward,Plan.loss,Plan.bill,due,extra₁,extra,
    if_neg hz,if_neg he,if_pos (show 2≤j by omega),show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide,show (2:ℕ)≤2 by decide,if_true,if_false] at hh ⊢
  exact hh

theorem Budget.no_cube (b : Budget I Δ hit μ J good H) (c : Tags I μ J t H s w)
    (ht : (∑i∈I,(t i).toNat*μ i)≤H+4*s)
    (hf : Embedded I Δ hit μ t J H w s 3) : False := by
  have hs : Safe I Δ hit J good (fun i => (μ i)-(t i).toNat) (fun i => due 3 (μ i) (t i) (J i)) (H+w-(132162+s)) :=
    safe_cube c hf
  refine b.refute (v:=6722901290952600000) (x:=4047460622161750000) (c:=fun i => 1287172877847155000*center_base (μ i) (t i)+411580404184950000*((t i).toNat*(μ i))+663528782967895000*due 3 (μ i) (t i) (J i))
    plancube Kq hs Kq
    (fun i hi => cube_check _ _ _ (b.max i hi) (c.cond i hi)) ?_
  change 888512080414877521200000+(∑i∈I,(1287172877847155000*center_base (μ i) (t i)+411580404184950000*((t i).toNat*(μ i))+663528782967895000*due 3 (μ i) (t i) (J i)))+359968450769200000*(H+w-(132162+s)) ≤
      2362282065000000000*H+359968450769200000*(∑i∈I,due 3 (μ i) (t i) (J i))
  have hbase := c.eq
  have htop := hf.top
  simp only [sum_add_distrib,←mul_sum,sum_const_zero]
  omega

end
section
def plandouble : Plan := ⟨998,263,14668,683,37,0,0⟩
theorem double_check (u j : ℕ) (a : Bool) (hu : u≤5)
    (hj : j≠0 → u=4 ∧ a=false) :
    ticket plandouble 7502603067212776516 u j (u-2*a.toNat) (u-2*a.toNat-1) (2218737834151549824*center_base u a+1221956502912850176*(a.toNat*u)+1448207232932400000*(u-2*a.toNat-1)) := by
  by_cases hz : j=0
  · subst j;cases a <;> interval_cases u <;> decide +kernel
  obtain ⟨rfl,rfl⟩ := hj hz
  by_cases he : j=1
  · subst j;decide +kernel
  have hh : ticket plandouble 7502603067212776516 4 2 (4-2*false.toNat) (4-2*false.toNat-1) (2218737834151549824*center_base 4 false+1221956502912850176*(false.toNat*4)+1448207232932400000*(4-2*false.toNat-1)) := by decide +kernel
  simp only [ticket,Plan.target,Plan.output,Plan.reward,Plan.loss,Plan.bill,due,extra₁,extra,
    if_neg hz,if_neg he,if_pos (show 2≤j by omega),show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide,show (2:ℕ)≤2 by decide,if_true,if_false] at hh ⊢
  exact hh

theorem Budget.no_double (b : Budget I Δ hit μ J good H) (c : Tags I μ J t H s w)
    (ht : (∑i∈I,(t i).toNat*μ i)≤H+4*s)
    (hn : Δ.Nonempty) (hf : ∀x∈Δ, 2*132162+2*s+(∑i∈I, if i∈hit x then μ i-2*(t i).toNat
      else μ i-2*(t i).toNat-1) ≤ H+w) : False := by
  have hs : Safe I Δ hit J good (fun i => (μ i)-2*(t i).toNat) (fun i => (μ i)-2*(t i).toNat-1) (H+w-(2*132162+2*s)) :=
    by
    refine safe_plain (fun _ _ => Nat.sub_le ..) fun z hz => ?_
    have := hf z hz
    omega
  refine b.refute (v:=11771365802470999296) (x:=7502603067212776516) (c:=fun i => 2218737834151549824*center_base (μ i) (t i)+1221956502912850176*((t i).toNat*(μ i))+1448207232932400000*((μ i)-2*(t i).toNat-1))
    plandouble Kq hs Kq
    (fun i hi => double_check _ _ _ (b.max i hi) (c.cond i hi)) ?_
  change 1555727247186172208957952+(∑i∈I,(2218737834151549824*center_base (μ i) (t i)+1221956502912850176*((t i).toNat*(μ i))+1448207232932400000*((μ i)-2*(t i).toNat-1)))+1448207232932400000*(H+w-(2*132162+2*s)) ≤
      4888901569996800000*H+1448207232932400000*(∑i∈I,((μ i)-2*(t i).toNat-1))
  have hbase := c.eq
  obtain ⟨z,hz⟩ := hn
  have hh := hf z hz
  simp only [sum_add_distrib,←mul_sum,sum_const_zero]
  omega

end
end Aster71.Plane.Cramer.Fourth
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
open Cramer.Fourth
variable [Infinite k] [CharP k 2130706433] {J : α→ℕ} {ρ : α→k} {Δ : Finset k}
local notation "mc" => MvPolynomial.C
open Cramer.Directions
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem Firm.no_four
    (h : Firm Γ g S T I site value A B) (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) :
    False := by
  have hB : (polar k B).natDegree=3 := by
    rw [polar_natDegree]
    have := h.den_range hδ
    omega
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  obtain ⟨J,ρ,p,s,t,w,Δ,hΔ,hv,hw,ht,hcent,hcases⟩ :=
    h.tensor_physical hδ hB (h.quartic_row hδ) (fun i _ => (hμ i).1)
  rcases hcent with he|he
  · exact h.faint hδ hB p he hμ
  have b := h.quartic_budget hδ p hΔ hv hμ
  have htag : Tags I μ J t (altitude 132162 (law A B)) s w :=
    ⟨hw,fun i hi hj => ⟨(p.strong i hi hj).1,ht i hi hj⟩⟩
  rcases hcases with ⟨hc,hr⟩|⟨d,hd,hd'⟩
  · refine b.no_visible htag hc ?_
    intro z hz
    apply le_trans _ (hr z hz)
    refine sum_le_sum fun i _ => ?_
    by_cases hj : J i=1 <;> simp [favored,hj]
  by_cases h₁ : d≤1
  · exact b.no_line htag he h₁ hd
  by_cases h₂ : d=2
  · rcases hd' h₂ with hl|hl
    · exact b.no_plug htag hl
    exact b.no_double htag he (card_pos.mp (by have := h.large;omega)) hl
  have h₃ : d=3 := by have := hd.deg;omega
  subst d
  exact b.no_cube htag he hd


end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
open Cramer.Fourth
variable [Infinite k] [CharP k 2130706433] {J : α→ℕ} {ρ : α→k} {Δ : Finset k}
local notation "mc" => MvPolynomial.C
open Origin Pentagon
def FirstWindow (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Form k} {δ : ℕ},
    Firm Γ g S T I site value A B → δ=max (degreeOf 1 A) (degreeOf 1 B+1) →
    5≤δ → δ≤7 →
    (δ=degreeOf 1 B+1 ∨
       ((degreeOf 1 A=6 ∧ degreeOf 1 B=4) ∨ (degreeOf 1 A=7 ∧ degreeOf 1 B=5))) → False

theorem FirstWindow.closed (hf : FirstWindow k) : Closed k := by
  intro α Γ g S T I site value A B h
  let d:=max (degreeOf 1 A) (degreeOf 1 B+1)
  have hd : d=max (degreeOf 1 A) (degreeOf 1 B+1) := rfl
  obtain ⟨hl,hu⟩ := h.range_seven hd
  have hn : 5≤d := by
    by_contra! he
    exact h.no_four (by omega)
  refine hf h hd hn hu ?_
  rcases h.den_range hd with he|⟨he,_⟩
  · exact .inl he
  exact .inr (h.lower_gap hd (by omega))

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
