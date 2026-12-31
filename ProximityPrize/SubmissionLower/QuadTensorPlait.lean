import ProximityPrize.SubmissionLower.QuadTensorPair
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange
import ProximityPrize.SubmissionLower.QuadShoreArcJet
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadJetAltitude
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.Trim
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
section
open scoped Classical
variable {k : Type} [Field k] {D E B L n s : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
private theorem draw_space (D B L : ℕ) (α r : k) (P : Poly k) :
    limited D B L P ↔ ∃ f : Col D B L → Polynomial k, draw α r f=P := by
  let v (r t : Polynomial k) := fun e : Col D B L => adapted B r t e.val
  have h : LinearMap.range (Fintype.linearCombination (Polynomial k) (v 0 0)) =
      LinearMap.range (Fintype.linearCombination (Polynomial k) (v (pc r) (px-pc α))) := by
    rw [Fintype.range_linearCombination,Fintype.range_linearCombination]
    exact (space_eq D B L (pc r) (px-pc α)).symm
  have h₁ (f : Col D B L → Polynomial k) :
      Fintype.linearCombination (Polynomial k) (v 0 0) f=pack f := by
    simp only [v,Fintype.linearCombination_apply,pack,smul_eq_C_mul,mon,adapted_zero,
      map_zero,sub_zero]
  have h₂ (f : Col D B L → Polynomial k) :
      Fintype.linearCombination (Polynomial k) (v (pc r) (px-pc α)) f=draw α r f := by
    simp only [v,Fintype.linearCombination_apply,draw,smul_eq_C_mul]
  have hh := SetLike.ext_iff.mp h P
  simp only [LinearMap.mem_range,h₁,h₂] at hh
  rw [← hh]
  constructor
  · exact fun hp => ⟨_,unpack_eq P hp⟩
  · rintro ⟨f,rfl⟩
    exact pack_support _

private def wide (f : Col D B L → Polynomial k) (z : Col E B L) : Polynomial k :=
  if h : z.val∈box D B L then f ⟨z.val,h⟩ else 0

private theorem draw_wide (hD : D≤E) (α r : k) (f : Col D B L → Polynomial k) :
    draw α r f=draw α r (wide (E:=E) f) := by
  let i : Col D B L → Col E B L := fun e => ⟨e.val,by
    have := mem_box.mp e.property
    exact mem_box.mpr (by omega)⟩
  unfold draw
  refine Fintype.sum_of_injective i (fun a b h => Subtype.ext (congrArg (fun e : Col E B L => e.val) h)) _ _ ?_ ?_
  · intro a ha
    have hn : a.val∉box D B L := fun h => ha ⟨⟨a.val,h⟩,rfl⟩
    simp [wide,hn]
  · intro a
    simp [wide,i,a.property]

private theorem draw_sub (α r : k) (f g : Col E B L → Polynomial k) (M : Polynomial k) :
    C M * draw α r f-draw α r g = draw α r (fun i => M*f i-g i) := by
  simp only [draw,Finset.mul_sum,map_sub,map_mul,sub_mul,mul_assoc,sum_sub_distrib]

theorem crop {P Q : Poly k} {α r : k} {M : Polynomial k}
    (hD : D≤E) (hP : limited E B L P) (hQ : limited D B L Q)
    (hM : ¬(px-pc α)^(s+1) ∣ M)
    (h : C (px-pc α)^(n+s) ∣ tube α r (C M*P-Q)) :
    ∃ R : Poly k, limited D B L R ∧ C (px-pc α)^n ∣ tube α r (P-R) := by
  obtain ⟨f,rfl⟩ := (draw_space _ _ _ α r P).mp hP
  obtain ⟨g,rfl⟩ := (draw_space _ _ _ α r Q).mp hQ
  let a : Col D B L → Polynomial k := fun e => f ⟨e.val,by
    have := mem_box.mp e.property
    exact mem_box.mpr (by omega)⟩
  refine ⟨draw α r a,(draw_space _ _ _ α r _).mpr ⟨_,rfl⟩,?_⟩
  rw [draw_wide hD _ _ g,draw_sub,tube_draw] at h
  rw [draw_wide hD _ _ a,← one_mul (draw α r f),← map_one (C (R:=Polynomial k)),
    draw_sub,tube_draw]
  intro e
  simp only [one_mul,wide]
  split_ifs with he
  · simp [a]
  · have h₀ := h e
    simp only [wide,dif_neg he,sub_zero] at h₀
    rw [sub_zero]
    by_cases hx : n≤wt B e.val
    · simp [Nat.sub_eq_zero_of_le hx]
    have h₁ := divide_ord (Polynomial.prime_X_sub_C α) _ _ hM h₀
    exact (pow_dvd_pow _ (by omega)).trans h₁

end
section
open Polynomial in
private theorem bounded_crt {k J : Type} [Field k] [Fintype J]
    (site : J → k) (hs : Function.Injective site) (n : ℕ) (g : J → (Polynomial k)) :
    ∃ f : (Polynomial k), f.natDegree ≤ Fintype.card J*n ∧
      ∀ i, (px-pc (site i))^n ∣ f-g i := by
  classical
  let B (i : J) := (px-pc (site i))^n
  let D := ∏ i, B i
  let A (i : J) : Ideal (Polynomial k) := Ideal.span {B i}
  have hB (i : J) : (B i).Monic := (monic_X_sub_C _).pow _
  have hD : D.Monic := monic_prod_of_monic univ B fun i _ => hB i
  have hdeg : D.natDegree = Fintype.card J*n := by
    unfold D
    rw [natDegree_prod_of_monic univ B fun i _ => hB i]
    simp [B,natDegree_pow]
  have hA : Pairwise (Function.onFun IsCoprime A) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (pairwise_coprime_X_sub_C hs hij).pow
  obtain ⟨a,ha⟩ := Ideal.exists_forall_sub_mem_ideal hA g
  refine ⟨a %ₘ D,?_,fun i => ?_⟩
  · apply natDegree_le_iff_degree_le.mpr
    rw [← hdeg,← degree_eq_natDegree hD.ne_zero]
    exact (degree_modByMonic_lt a hD).le
  · have hi : B i ∣ a-g i := Ideal.mem_span_singleton.mp (ha i)
    have hd : B i ∣ D := dvd_prod_of_mem B (mem_univ i)
    have ht := dvd_add (hd.trans (dvd_modByMonic_sub a D)) hi
    rwa [sub_add_sub_cancel] at ht

variable {κ : Type} {I : Finset κ} {site value : κ → k} {N R : ℕ}

theorem mesh_exact (hi : Set.InjOn site ↑I) {i : κ} (hm : i∈I) (s : ℕ) :
    ¬ (px-pc (site i))^(s+1) ∣ mesh I site s := by
  intro h
  rw [mesh,← Finset.prod_erase_mul _ _ hm,pow_succ, mul_comm _ ((px-pc (site i))^s),
    mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at h
  rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_prod] at h
  apply (Finset.prod_ne_zero_iff.mpr ?_) h
  intro j hj
  have hh := Finset.mem_erase.mp hj
  have hn : site i ≠ site j := fun eq => hh.1 (hi hh.2 hm eq.symm)
  simpa only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using
    pow_ne_zero s (sub_ne_zero.mpr hn)

theorem paste {q : κ → ℕ} (hi : Set.InjOn site ↑I) (hR : N*D+I.card*n ≤ R)
    {P : Poly k} (hn : ∀ i ∈ I, q i ≤ n)
    (hp : ∀ i ∈ I,∃ Q : Poly k, limited D B L Q ∧
      C (px-pc (site i))^(q i) ∣ tube (site i) (value i) (P-Q)) :
    ∃ Q : Poly k, limited D B L Q ∧ altitude N Q ≤ R ∧
      ∀ i∈I,C (px-pc (site i))^(q i) ∣ tube (site i) (value i) (P-Q) := by
  choose Q hq hd using fun i : I => hp i i.property
  have hs : Function.Injective (fun i : I => site i) :=
    fun i j h => Subtype.ext (hi i.property j.property h)
  choose f hdeg hf using fun e : Col D B L => bounded_crt _ hs n (fun i => (Q i).coeff (key e))
  refine ⟨pack f,pack_support _,(altitude_pack f N R (by omega)).mpr ?_,?_⟩
  · intro e
    have hh := hdeg e
    rw [Fintype.card_coe] at hh
    have := Nat.mul_le_mul_left N ((mem_box.mp e.property).1)
    omega
  intro i hm
  let t : I := ⟨i,hm⟩
  let a : Col D B L → Polynomial k := fun e => (Q t).coeff (key e)
  have hqa : pack a=Q t := unpack_eq (Q t) (hq t)
  have hdiff : C (px-pc (site i))^n ∣ pack f-Q t := by
    rw [← hqa,pack,pack,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro e he
    rw [← sub_mul,← map_sub,← map_pow]
    exact dvd_mul_of_dvd_left (map_dvd (C (σ:=Fin 4)) (hf e t)) _
  have hc := map_dvd (tube (site i) (value i)) hdiff
  rw [map_pow,show tube (site i) (value i) (C (px-pc (site i))) =
    C (px-pc (site i)) by simp [tube]] at hc
  rw [show P-pack f=(P-Q t)-(pack f-Q t) by abel,map_sub (tube _ _)]
  exact dvd_sub (hd t) ((pow_dvd_pow _ (hn i hm)).trans hc)

end
end
section
open scoped Classical Pointwise
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem slim_sub {P Q : Poly k} (hP : limited D B L P) (hQ : limited D B L Q) :
    limited D B L (P-Q) := by
  intro u hu
  exact (Finset.mem_union.mp (support_sub _ _ _ hu)).elim (hP u) (hQ u)
theorem slim_up {P : Poly k} (hP : limited D B L P) (p : ℕ) :
    limited (D+p) B L P :=
  fun u hu => ⟨(hP u hu).1.trans (Nat.le_add_right ..),(hP u hu).2⟩
theorem slim_mul {P Q : Poly k} (hP : limited δ e 1 P)
    (hQ : limited (D-δ) (B-e) (L-1) Q) (w : Room δ e D B L) :
    limited D B L (P*Q) := by
  intro u hu
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have := hP _ ha
  have hh := hQ _ hb
  obtain ⟨_,_,_,_,_⟩ := w
  simp only [Finsupp.add_apply]
  omega

theorem short_sub {P Q : Poly k} (hP : limited D B L P) (hQ : limited D B L Q)
    (hp : altitude N P≤R) (hq : altitude N Q≤R) (hr : N*D≤R) : altitude N (P-Q) ≤ R := by
  let a := fun e : Col D B L => P.coeff (key e)
  let b := fun e : Col D B L => Q.coeff (key e)
  have ea : pack a=P := unpack_eq P hP
  have eb : pack b=Q := unpack_eq Q hQ
  have ec : pack (a-b)=P-Q := by
    rw [←ea,←eb]
    simp [pack,sub_mul,sum_sub_distrib]
  rw [←ec,altitude_pack _ _ _ hr]
  rw [←ea,altitude_pack _ _ _ hr] at hp
  rw [←eb,altitude_pack _ _ _ hr] at hq
  intro z
  rw [Pi.sub_apply]
  exact (Nat.add_le_add_right (Polynomial.natDegree_sub_le _ _) _).trans
    (by have := hp z; have hh := hq z; omega)

theorem adjust (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F (D+p) B L)
    (hr : N*D+altitude N F+I.card*n≤R) (hrp : N*(D+p)≤R)
    {P Q G : Poly k}
    (hP : Fits I site value N R D B L 0 P)
    (hQ : Fits I site value N R (D+p) B L n Q)
    (hG : Fits I site value N r D B L (n+s) G)
    (ep : ∀ z∈Γ,see g S T Q z=see g S T P z)
    (eg : ∀ z∈Γ,see g S T G z=mesh I site s * see g S T P z) :
    ∃ W, Fits I site value N R D B L n W ∧
        ∀ z∈Γ,see g S T W z=see g S T P z := by
  have hM := hP.shift s (le_refl _) (by omega)
  have hu := slim_sub hQ.1 (slim_up hP.1 p)
  have hv := slim_sub hG.1 hM.1
  obtain ⟨U,he⟩ := hc _ hu (by
    intro z hz
    have hh := ep _ hz
    unfold see at *
    rw [map_sub,hh,sub_self])
  obtain ⟨V,hf⟩ := hc.down _ hv (by
    intro z hz
    have hh := eg _ hz
    unfold see at *
    simp [hh])
  rw [he] at hu
  rw [hf] at hv
  have hU := sieve_divide h.ne h.weight h.velocity h.fst h.snd hu
  have hV := sieve_divide h.ne h.weight h.velocity h.fst h.snd hv
  have hd : N*(D-δ)+I.card*n ≤ R-altitude N F := by
    have := Nat.mul_le_mul_left N (Nat.sub_le D δ)
    omega
  obtain ⟨W,hW,hw,h₁⟩ := paste (site:=site) (value:=value) (P:=U)
    (B:=B-e) (L:=L-1) (q:=fun i => n-μ i) h.inj hd (fun i hi => Nat.sub_le ..) (by
      intro i hi
      by_cases hh : n≤μ i
      · refine ⟨0,by intro u hu;simp at hu,?_⟩
        simp [Nat.sub_eq_zero_of_le hh]
      apply crop (Nat.sub_le_sub_right (Nat.le_add_right D p) δ) hU hV
        (mesh_exact h.inj hi s)
      have hvv : C (px-pc (site i))^(n+s) ∣
          tube (site i) (value i) (F*(C (mesh I site s)*U-V)) := by
        rw [show F*(C (mesh I site s)*U-V) = C (mesh I site s)*Q-G by
          linear_combination -C (mesh I site s)*he+hf]
        rw [map_sub (tube _ _)]
        have hs := (hQ.shift s le_rfl hrp).2.2 i hi
        exact dvd_sub hs (hG.2.2 i hi)
      have hx := divide_tube _ _ _ _ (h.upper i hi) hvv
      rwa [show n-μ i+s=n+s-μ i by omega])
  have hm := slim_mul h.size hW w
  have ht : altitude N (F*W) ≤ R := (altitude_product (le_refl _) hw).trans (by omega)
  refine ⟨P+F*W,⟨?_,?_,?_⟩,?_⟩
  · intro u hh
    exact (Finset.mem_union.mp (support_add hh)).elim (hP.1 u) (hm u)
  · have hn : limited D B L (-(F*W)) := fun u hu => hm u (by simpa using hu)
    have ha : altitude N (-(F*W))≤R := by simpa [altitude] using ht
    simpa using short_sub hP.1 hn hP.2.1 ha (by omega)
  · intro i hi
    rw [show P+F*W=Q-F*(U-W) by linear_combination -he,map_sub (tube _ _),map_mul (tube _ _)]
    exact dvd_sub (hQ.2.2 i hi) ((pow_dvd_pow _ (show n≤μ i+(n-μ i) by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul (h.lower i hi) (h₁ i hi)))
  · intro z hz
    have hh := h.zero z hz
    unfold see at *
    simp [hh]

end
section
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
def Bonus (Γ : Finset ι) (g : ι → Polynomial k) (S T : ι → k) (I : Finset κ)
    (site value : κ → k) (N D B L n k₀ p gain : ℕ) : Prop :=
  ∃ R₀ : ℕ, ∀ R : ℕ, R₀≤R → ∀ V : Space Γ k,
    Represents g S T I site value N R (D+p) B L n V →
    ∃ E : Space Γ k, Module.Finite k E ∧ gain+finrank k V ≤ finrank k E ∧
      (∀ f ∈ E, ∃ G : Poly k, Fits I site value N R (D+p) B L 0 G ∧
        ∀ z : ↥Γ, f z=see g S T G z.val) ∧
      (∀ f ∈ E, ∀ z : ↥Γ, ∀ i∈I, (g z.val).eval (site i)=value i →
        (px-pc (site i))^n ∣ f z) ∧
      (∀ f ∈ E, ∀ P G Q : Poly k, ∀ a : Polynomial k, ∀ r : ℕ,
        Fits I site value N R D B L 0 P →
        Fits I site value N (R+k₀*I.card) D B L (n+k₀) G →
        Fits I site value N r (D+p) B L (n+p) Q →
        (∀ i∈I,a.eval (site i)=value i) →
        (∀ z : ↥Γ, f z=see g S T P z.val) →
        (∀ z : ↥Γ, mesh I site k₀ * f z=see g S T G z.val) →
        (∀ z : ↥Γ, (g z.val-a)^p*f z=see g S T Q z.val) → f∈V)

end
section
private theorem ranks {U V W E «Y» «Z» : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup E] [AddCommGroup «Y»] [AddCommGroup «Z»]
    [Module k U] [Module k V] [Module k W] [Module k E] [Module k «Y»] [Module k «Z»]
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k W] [Module.Finite k E]
    [Module.Finite k «Y»] [Module.Finite k «Z»]
    (J : (U × V) →ₗ[k] W) (T : (LinearMap.ker J × E) →ₗ[k] «Z»)
    (π : LinearMap.ker T →ₗ[k] «Y») (hi : Function.Injective π) :
    finrank k U + finrank k V + finrank k E ≤ finrank k W + finrank k «Z» + finrank k «Y» := by
  rw [← Module.finrank_prod,← J.finrank_range_add_finrank_ker,add_assoc,
    ← Module.finrank_prod,← T.finrank_range_add_finrank_ker,← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Submodule.finrank_le _) (Submodule.finrank_le _))
    (LinearMap.finrank_le_finrank_of_injective hi)

theorem joint {U V W E «Y» : Space Γ k} [Module.Finite k U] [Module.Finite k V]
    [Module.Finite k W] [Module.Finite k E] [Module.Finite k «Y»]
    {Δ : Finset ι} (hΔ : Δ⊆Γ) (a b : ι → Polynomial k)
    (ha : ∀ u∈U,(fun z : ↥Γ => a z.val * u z)∈W)
    (hb : ∀ v∈V,(fun z : ↥Γ => b z.val * v z)∈W)
    (hn : ∀ z∈Γ,b z ≠ 0)
    (hd : ∀ u∈U,∀ f∈E,(∀ z : ↥Δ,u ⟨z.val,hΔ z.property⟩ =
      b z.val*f ⟨z.val,hΔ z.property⟩) → ∀ z : ↥Γ,u z=b z.val*f z)
    (hp : ∀ u∈U,∀ v∈V,(∀ z : ↥Γ,a z.val*u z=b z.val*v z) →
       ∀ f∈E, ∀ z : ↥Γ, u z-b z.val*f z≠0 →
         n≤(u z-b z.val*f z).natDegree ∧ (u z-b z.val*f z).natDegree≤R)
    (heal : ∀ u∈U,∀ v∈V,∀ f∈E,(∀ z : ↥Γ,u z=b z.val*f z) →
       (∀ z : ↥Γ,v z=a z.val*f z) → f∈«Y») :
    finrank k U + finrank k V + finrank k E ≤
      finrank k W + Δ.card*(R+1-n) + finrank k «Y» := by
  let J : (U × V) →ₗ[k] W :=
    { toFun := fun t => ⟨_, W.sub_mem (ha _ t.1.property) (hb _ t.2.property)⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        funext z
        change a z.val * (s.1.val z + t.1.val z) - b z.val * (s.2.val z + t.2.val z) =
          (a z.val*s.1.val z-b z.val*s.2.val z)+(a z.val*t.1.val z-b z.val*t.2.val z)
        ring
      map_smul' := by
        intro c t
        apply Subtype.ext
        funext z
        change a z.val * (c • t.1.val z) - b z.val * (c • t.2.val z) =
          c • (a z.val*t.1.val z-b z.val*t.2.val z)
        rw [smul_sub,mul_smul_comm,mul_smul_comm] }
  let T : (LinearMap.ker J × E) →ₗ[k] ((↥Δ × Fin (R+1-n)) → k) :=
    { toFun := fun f i => (f.1.val.1.val ⟨i.1.val,hΔ i.1.property⟩ -
          b i.1.val * f.2.val ⟨i.1.val,hΔ i.1.property⟩).coeff (n+i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add,Polynomial.coeff_sub,mul_add]
        abel
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_sub,Polynomial.coeff_smul,mul_smul_comm,mul_sub] }
  have rel (f : LinearMap.ker T) :
      (∀ z : ↥Γ,f.val.1.val.1.val z=b z.val*f.val.2.val z) ∧
      (∀ z : ↥Γ,f.val.1.val.2.val z=a z.val*f.val.2.val z) := by
    have he (z : ↥Γ) : a z.val*f.val.1.val.1.val z=b z.val*f.val.1.val.2.val z :=
      sub_eq_zero.mp (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp f.val.1.property)) z)
    have hu (z : ↥Γ) : f.val.1.val.1.val z=b z.val*f.val.2.val z := by
      refine hd _ f.val.1.val.1.property _ f.val.2.property ?_ z
      intro y
      let z' : ↥Γ := ⟨y.val,hΔ y.property⟩
      apply sub_eq_zero.mp
      let P := f.val.1.val.1.val z' - b z'.val * f.val.2.val z'
      change P = 0
      by_contra hn₀
      obtain ⟨hl,hr⟩ := hp _ f.val.1.val.1.property _ f.val.1.val.2.property he
        _ f.val.2.property z' hn₀
      let i : Fin (R+1-n) := ⟨P.natDegree-n,by unfold P; omega⟩
      have h := congrFun (LinearMap.mem_ker.mp f.property) (y,i)
      change P.coeff (n+(P.natDegree-n)) = 0 at h
      rw [Nat.add_sub_of_le (show n≤P.natDegree from hl)] at h
      exact Polynomial.leadingCoeff_ne_zero.mpr hn₀ h
    refine ⟨hu,fun z => ?_⟩
    apply mul_left_cancel₀ (hn z.val z.property)
    rw [← he,hu,mul_left_comm]
  let π : LinearMap.ker T →ₗ[k] «Y» :=
    { toFun := fun f => ⟨_,heal _ f.val.1.val.1.property _ f.val.1.val.2.property
        _ f.val.2.property (rel f).1 (rel f).2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective π := by
    intro f g h
    have he : f.val.2.val = g.val.2.val := congrArg (fun t : «Y» => t.val) h
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext he)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext z
      rw [(rel f).1,he,(rel g).1]
    · funext z
      rw [(rel f).2,he,(rel g).2]
  have hh := ranks J T π hi
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] using hh

end
section
theorem zero_bonus (h : Data Γ g S T I site value F δ e N μ) (w : Room δ e D B L)
    (hc : Cuts Γ g S T F (D+p) B L) (n s : ℕ) :
    Bonus Γ g S T I site value N D B L n s p 0 := by
  refine ⟨N*(D+p)+altitude N F+I.card*n,fun R hr V hV => ?_⟩
  obtain ⟨«Z»,hz,hZ,_⟩ := h.compute (w.up p) hc _ _ hr
  have he : V=«Z» := SetLike.ext fun f => (hV f).trans (hZ f).symm
  subst «Z»
  refine ⟨V,hz,by simp,?_,?_,?_⟩
  · intro f hf
    obtain ⟨G,hg,hf⟩ := (hV f).mp hf
    exact ⟨G,⟨hg.1,hg.2.1,fun i hi => by simp⟩,hf⟩
  · intro f hf z i hi hv
    obtain ⟨G,hg,hf⟩ := (hV f).mp hf
    rw [hf]
    exact tube_eval (S z.val) (T z.val) hv (hg.2.2 i hi)
  · exact fun f hf _ _ _ _ _ _ _ _ _ _ _ _ => hf

theorem band (h : Data Γ g S T I site value F δ e N μ)
    {G P : Poly k} (hr : N*D≤R)
    (hG : Fits I site value N (R+s*I.card) D B L (n+s) G)
    (hP : Fits I site value N R D B L 0 P)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (a : Polynomial k) (ha : ∀ i∈I,a.eval (site i)=value i)
    (z : ↥Γ) {u f : Polynomial k}
    (hu : u=see g S T G z.val) (hf : f=see g S T P z.val)
    (he : mesh I site s ∣ (g z.val-a)^p*u)
    (ht : ∀ i ∈ I,(g z.val).eval (site i)=value i → (px-pc (site i))^n ∣ f)
    (hn : u-mesh I site s*f≠0) :
    s*I.card+n*A≤(u-mesh I site s*f).natDegree ∧ (u-mesh I site s*f).natDegree≤R+s*I.card := by
  constructor
  · let m := fun i => s + (if (g z.val).eval (site i)=value i then n else 0)
    have hsum : s*I.card+n*A ≤ ∑ i∈I, m i := by
      unfold m
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        smul_eq_mul,smul_eq_mul,mul_comm s,mul_comm n]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right n (hit _ z.property)) _
    refine hsum.trans (product_bound h.inj hn ?_)
    intro i hi
    unfold m
    split
    · rename_i hi'
      rw [pow_add]
      apply dvd_sub
      · rw [← pow_add,add_comm,hu]
        exact tube_eval (S z.val) (T z.val) hi' (hG.2.2 i hi)
      · exact mul_dvd_mul (mesh_div (site:=site) hi s) (ht i hi hi')
    · rename_i hi'
      rw [add_zero]
      refine dvd_sub ?_ (dvd_mul_of_dvd_left (mesh_div (site:=site) hi s) _)
      refine (Polynomial.prime_X_sub_C (site i)).pow_dvd_of_dvd_mul_left s ?_
        ((mesh_div (site:=site) hi s).trans he)
      intro hd
      have hh := (Polynomial.prime_X_sub_C (site i)).dvd_of_dvd_pow hd
      rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,ha i hi,
        sub_eq_zero] at hh
      exact hi' hh
  rw [hu,hf]
  refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · exact hG.read_le (by omega) _ _ _ (h.height _ z.property)
  · apply Polynomial.natDegree_mul_le.trans
    rw [mesh_degree,add_comm]
    exact Nat.add_le_add_right (hP.read_le hr _ _ _ (h.height _ z.property)) _

end
end
section
variable {gain t : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem link (h : Data Γ g S T I site value F δ e N μ) (w : Room δ e D B L)
    (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    {U V W «X» «Y» «Z» J E : Space Γ k}
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    [Module.Finite k «X»] [Module.Finite k «Y»] [Module.Finite k «Z»]
    [Module.Finite k J] [Module.Finite k E]
    (hr : N*(D+p)+altitude N F+I.card*n≤R)
    (hv₀ : N*(D+p)≤r) {a : Polynomial k} (ha : ∀ i∈I,a.eval (site i)=value i)
    (hq : R+s*I.card+altitude N (pivot a^p)≤t)
    (hq' : r+s*I.card≤t)
    (hu : Represents g S T I site value N (R+s*I.card) D B L (n+s) U)
    (hv : Represents g S T I site value N r (D+p) B L (n+p) V)
    (hw : Represents g S T I site value N t (D+p) B L (n+s+p) W)
    (hx : Represents g S T I site value N R D B L 0 «X»)
    (hy : Represents g S T I site value N R D B L n «Y»)
    (hz : Represents g S T I site value N R (D+p) B L 0 «Z»)
    (hj : Represents g S T I site value N R (D+p) B L n J)
    (hE : gain+finrank k J ≤ finrank k E)
    (he₀ : ∀ f ∈ E, ∃ G : Poly k, Fits I site value N R (D+p) B L 0 G ∧
        ∀ z : ↥Γ, f z=see g S T G z.val)
    (he₁ : ∀ f ∈ E, ∀ z : ↥Γ, ∀ i∈I, (g z.val).eval (site i)=value i →
        (px-pc (site i))^n ∣ f z)
    (he₂ : ∀ f ∈ E, ∀ P G Q : Poly k, ∀ a : Polynomial k, ∀ r : ℕ,
        Fits I site value N R D B L 0 P →
        Fits I site value N (R+s*I.card) D B L (n+s) G →
        Fits I site value N r (D+p) B L (n+p) Q →
        (∀ i∈I,a.eval (site i)=value i) →
        (∀ z : ↥Γ, f z=see g S T P z.val) →
        (∀ z : ↥Γ, mesh I site s * f z=see g S T G z.val) →
        (∀ z : ↥Γ, (g z.val-a)^p*f z=see g S T Q z.val) → f∈J) :
    finrank k U + finrank k V + gain + finrank k J + finrank k «X» ≤
      finrank k W + gap δ e D B L*(R+s*I.card+1-(s*I.card+n*A)) +
        finrank k «Y» + finrank k «Z» := by
  have hD : N*D≤N*(D+p) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  obtain ⟨Δ,hΔ,hd,_,hh⟩ := h.picked w
  have h₀ : «X» ⊔ E ≤ «Z» := by
    apply sup_le
    · intro f hf
      obtain ⟨P,hP,hf⟩ := (hx f).mp hf
      exact (hz f).mpr ⟨P,⟨slim_up hP.1 _,hP.2⟩,hf⟩
    · exact fun f hf => (hz f).mpr (he₀ f hf)
  have h₁ := Submodule.finrank_mono h₀
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq «X» E
  have h₃ := Nat.mul_le_mul_right (R+s*I.card+1-(s*I.card+n*A)) hd
  suffices h₄ : finrank k U + finrank k V + finrank k ↥(«X» ⊓ E) ≤ finrank k W +
      Δ.card*(R+s*I.card+1-(s*I.card+n*A)) + finrank k «Y» by omega
  refine joint hΔ (fun z => (g z-a)^p) (fun _ => mesh I site s) ?_ ?_
    (fun _ _ => mesh_ne I site s) ?_ ?_ ?_
  · intro u hU
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    refine (hw _).mpr ⟨G*pivot a^p,hG.raise p ha hq,?_⟩
    intro z
    rw [hu]
    simp [see,pivot,mul_comm]
  · intro v hV
    obtain ⟨G,hG,hv⟩ := (hv _).mp hV
    have ht := hG.shift s hq' hv₀
    rw [add_right_comm] at ht
    refine (hw _).mpr ⟨C (mesh I site s)*G,ht,?_⟩
    intro z
    rw [hv]
    simp [see]
  · intro u hU f hF he z
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    obtain ⟨P,hP,hf⟩ := (hx _).mp hF.1
    have hp := hP.shift s le_rfl (by omega)
    have hq := hh (G-C (mesh I site s)*P) (slim_sub hG.1 hp.1) (by
      intro j hj
      have hm := he ⟨j,hj⟩
      rw [hu,hf] at hm
      simpa [see,sub_eq_zero] using hm)
    have ht := hq z.val z.property
    rw [hu,hf]
    simpa [see,sub_eq_zero] using ht
  · intro u hU v hV he f hF z hn
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    obtain ⟨P,hP,hf⟩ := (hx _).mp hF.1
    exact band h (by omega) hG hP hit a ha z (hu z) (hf z) ⟨v z,he z⟩
      (he₁ f hF.2 z) hn
  intro u hU v hV f hF he₃ he₄
  obtain ⟨G,hG,hu⟩ := (hu _).mp hU
  obtain ⟨P,hP,hf⟩ := (hx _).mp hF.1
  obtain ⟨Q,hQ,hv⟩ := (hv _).mp hV
  have hG' (z : ↥Γ) := (he₃ z).symm.trans (hu z)
  have hQ' (z : ↥Γ) := (he₄ z).symm.trans (hv z)
  have hj' := he₂ f hF.2 P G Q a r hP hG hQ ha hf hG' hQ'
  obtain ⟨Q',hQ',hj'⟩ := (hj f).mp hj'
  obtain ⟨P',hP',hp⟩ := adjust h w hc (by omega) (by omega) hP hQ' hG
    (fun z hz => (hj' ⟨z,hz⟩).symm.trans (hf ⟨z,hz⟩))
    (fun z hz => (hG' ⟨z,hz⟩).symm.trans (congrArg _ (hf ⟨z,hz⟩)))
  exact (hy f).mpr ⟨P',hP',fun z => (hf z).trans (hp z.val z.property).symm⟩

end
end
end Aster71.Plane.Cramer.Sieve.Trim
end
noncomputable section
namespace Aster71.Plane.Cramer
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

private theorem trim_numbers {x y z g f R r m b p₀ a c d e t i j h u s gain α β γ χ «Y» J «X» «Z» : ℕ}
    (hr : m+b≤R)
    (hx : x+a+i=g*(R+1)+c+d+j)
    (hy : y+t+e=f*(r+1)+u+h)
    (hz : z+t+s=f*(r+m+1)+u+p₀)
    (hh : «X»+γ=«Y»+α)
    (hl : «Z»+β=J+χ)
    (ht : x+y+gain+J+«X» ≤ z+g*(R+1-(m+b))+«Y»+«Z») :
    c+d+(m+b)*g+s+(j+h)+gain+α+β ≤ a+i+m*f+e+p₀+χ+γ := by
  have h₀ := congrArg (fun k => g*k) (show R+1-(m+b)+(m+b)=R+1 by omega)
  have h₁ : f*(r+m+1)=f*(r+1)+m*f := by ring
  rw [mul_add,mul_comm g (m+b)] at h₀
  omega

private theorem toll_none (D B L : ℕ) : toll D B L 0 = 0 := by
  simp [toll,price,sq,tri]

theorem Data.trim (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (n k₀ : ℕ) {gain : ℕ}
    (extra : Trim.Bonus Γ g S T I site value N D B L n k₀ p gain) :
    altitude N F*cells (D-δ) (B-e) (L-1) + N*degrees (D-δ) (B-e) (L-1) +
    (k₀*I.card+n*A)*gap δ e D B L +
    I.card*toll (D+p) B L (n+k₀+p) +
    (∑ i∈I,(toll (D-δ) (B-e) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-e) (L-1) (n+p-μ i))) +
    gain + I.card*toll D B L n +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n-μ i)) ≤
    N*degrees D B L + I.card*toll D B L (n+k₀) +
    k₀*I.card*gap δ e (D+p) B L +
    I.card*toll (D+p) B L (n+p) +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n+k₀+p-μ i)) +
    I.card*toll (D+p) B L n +
    (∑ i∈I,toll (D-δ) (B-e) (L-1) (n-μ i)) := by
  obtain ⟨R₀,extra⟩ := extra
  let f := Lagrange.interpolate I site value
  have hf : ∀ i∈I, f.eval (site i)=value i := fun i hi =>
    Lagrange.eval_interpolate_at_node value h.inj hi
  let R := N*(D+p)+altitude N F+I.card*n+n*A+R₀
  let r := R+k₀*I.card+altitude N (pivot f^p)+N*(D+p)+altitude N F+I.card*(n+p)
  have hD := Nat.mul_le_mul_left N (Nat.le_add_right D p)
  have hr : N*D+altitude N F+I.card*(n+k₀) ≤ R+k₀*I.card := by
    rw [Nat.mul_add I.card n k₀,mul_comm I.card k₀]
    unfold R
    omega
  have ht : N*(D+p)+altitude N F+I.card*(n+p) ≤ r := by unfold r;omega
  have hu : N*(D+p)+altitude N F+I.card*(n+k₀+p) ≤ r+k₀*I.card := by
    rw [add_right_comm n k₀,Nat.mul_add I.card (n+p),mul_comm k₀]
    omega
  have hR : N*(D+p)+altitude N F+I.card*n≤R := by unfold R;omega
  obtain ⟨U,hU,u,du⟩ := h.compute w hc.down _ _ hr
  obtain ⟨V,hV,v,dv⟩ := h.compute (w.up p) hc _ _ ht
  obtain ⟨W,hW,z,dw⟩ := h.compute (w.up p) hc _ _ hu
  obtain ⟨«X»,hX,x,dx⟩ := h.compute w hc.down 0 R (by rw [mul_zero];omega)
  obtain ⟨«Y»,hY,y,dy⟩ := h.compute w hc.down n R (by omega)
  obtain ⟨«Z»,hZ,c,dz⟩ := h.compute (w.up p) hc 0 R (by rw [mul_zero];omega)
  obtain ⟨J,hJ,j,dj⟩ := h.compute (w.up p) hc n R hR
  obtain ⟨E,hE,he,he₀,he₁,he₂⟩ := extra R (by unfold R;omega) J j
  letI : Module.Finite k U := hU
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  letI : Module.Finite k «X» := hX
  letI : Module.Finite k «Y» := hY
  letI : Module.Finite k «Z» := hZ
  letI : Module.Finite k J := hJ
  letI : Module.Finite k E := hE
  have gg := Trim.link h w hc hit hR (by omega : N*(D+p)≤r) hf
    (by unfold r;omega : R+k₀*I.card+altitude N (pivot f^p)≤r+k₀*I.card) le_rfl
    u v z x y c j he he₀ he₁ he₂
  rw [Finset.sum_add_distrib]
  rw [add_assoc (gap _ _ _ _ _ * _) _ (N * degrees _ _ _)] at dv dw
  simp only [Nat.zero_sub,toll_none,mul_zero,add_zero,Finset.sum_const_zero] at dx dz
  have hl : finrank k «X»+(∑ i∈I,toll (D-δ) (B-e) (L-1) (n-μ i)) =
      finrank k «Y»+I.card*toll D B L n := by omega
  have hh : finrank k «Z»+(∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n-μ i)) =
      finrank k J+I.card*toll (D+p) B L n := by omega
  exact trim_numbers (by unfold R;omega : k₀*I.card+n*A≤R+k₀*I.card) du dv dw hl hh gg

end Sieve
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem eight_fee (u : ℕ) (hu : u≤9) :
    toll 134 39 5499 (215-u) + toll 39 39 5499 (25-u) ≤
      toll 39 39 5499 (120-u) + toll 134 39 5499 (120-u) + toll 134 39 5499 (25-u)
        + 10517320000000 := by
  interval_cases u <;> decide +kernel

theorem Data.not_eight (h : Data Γ g S T I site value F 8 1 132162 μ)
    (hc : Cuts Γ g S T F 142 40 5500)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hh : 8*132162≤altitude 132162 F)
    (hμ : ∀ i∈I, μ i≤9) : False := by
  have w : Room 8 1 47 40 5500 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=95) w hc hit 25 95 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => eight_fee (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at hq
  change altitude 132162 F*24805000000 + 85235238660000000 +
    (95*I.card+25*178305)*9934629148 + I.card*20536083630632 +
    (∑ i∈I,(toll 39 39 5499 (120-μ i)+toll 134 39 5499 (120-μ i))) + 0 +
    I.card*215821459132 + (∑ i∈I,toll 134 39 5499 (25-μ i)) ≤
    142329024891197256 + I.card*3091826994172 + 95*I.card*12851228043 +
    I.card*6683898595875 + (∑ i∈I, toll 134 39 5499 (215-μ i)) +
    I.card*231708484657 + (∑ i∈I,toll 39 39 5499 (25-μ i)) at ht
  omega

end Aster71.Plane.Cramer.Sieve
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : (Polynomial k)}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → (Polynomial k)} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
open Cramer.Sieve
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem Firm.range_seven [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1)) :
    4≤δ ∧ δ≤7 := by
  obtain ⟨hl,hu⟩ := h.range_eight hδ
  refine ⟨hl,?_⟩
  by_contra! hn
  have hd : δ=8 := by omega
  rw [hd] at hδ
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  obtain ⟨hh,hc⟩ := h.sieve_data (μ:=μ) (δ:=8) hδ hμ
  have hb := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hδ h.sites
    (fun i _ => (hμ i).1)).2
  exact hh.not_eight (hc 142 40 5500 5540 Dp Dp Dp Dp)
    h.hits h.size (resultant_altitude h.live hδ 132162).2 hb

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency false
open Trim
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def Current (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (I : Finset κ)
    (site value : κ→k) (D B L n s R gain cost : ℕ) :=
  ∃ Δ ⊆ Γ, Δ.card≤cost ∧ ∃ E : Space Γ k, Module.Finite k E ∧
    gain ≤ finrank k E ∧
    (∀ f∈E, ∀ z : ↥Γ, (f z).natDegree ≤ R ∧
      ∀ i∈I,(g z.val).eval (site i)=value i → (px-pc (site i))^n ∣ f z) ∧
    ∀ hΔ : Δ⊆Γ, ∀ f∈E, ∀ G : Poly k, limited D B L G →
      (∀ z : ↥Δ, mesh I site s*f ⟨z.val,hΔ z.property⟩=see g S T G z.val) →
      f=0 ∧ ∀ z∈Γ,see g S T G z=0

theorem band (h : Data Γ g S T I site value F δ e N μ)
    {G : Poly k} (hr : N*D≤R)
    (hG : Fits I site value N (R+s*I.card) D B L (n+s) G)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (a : Polynomial k) (ha : ∀ i∈I,a.eval (site i)=value i)
    (z : ↥Γ) {u f : Polynomial k}
    (hu : u=see g S T G z.val) (hf : f.natDegree≤R)
    (he : mesh I site s ∣ (g z.val-a)^p*u)
    (ht : ∀ i ∈ I,(g z.val).eval (site i)=value i → (px-pc (site i))^n ∣ f)
    (hn : u-mesh I site s*f≠0) :
    s*I.card+n*A≤(u-mesh I site s*f).natDegree ∧ (u-mesh I site s*f).natDegree≤R+s*I.card := by
  constructor
  · let m := fun i => s + (if (g z.val).eval (site i)=value i then n else 0)
    have hsum : s*I.card+n*A ≤ ∑ i∈I, m i := by
      unfold m
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        smul_eq_mul,smul_eq_mul,mul_comm s,mul_comm n]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right n (hit _ z.property)) _
    refine hsum.trans (product_bound h.inj hn ?_)
    intro i hi
    unfold m
    split
    · rename_i hi'
      rw [pow_add]
      apply dvd_sub
      · rw [← pow_add,add_comm,hu]
        exact tube_eval (S z.val) (T z.val) hi' (hG.2.2 i hi)
      · exact mul_dvd_mul (mesh_div (site:=site) hi s) (ht i hi hi')
    · rename_i hi'
      rw [add_zero]
      refine dvd_sub ?_ (dvd_mul_of_dvd_left (mesh_div (site:=site) hi s) _)
      refine (Polynomial.prime_X_sub_C (site i)).pow_dvd_of_dvd_mul_left s ?_
        ((mesh_div (site:=site) hi s).trans he)
      intro hd
      have hh := (Polynomial.prime_X_sub_C (site i)).dvd_of_dvd_pow hd
      rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,ha i hi,
        sub_eq_zero] at hh
      exact hi' hh
  rw [hu]
  refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · exact hG.read_le (by omega) _ _ _ (h.height _ z.property)
  · apply Polynomial.natDegree_mul_le.trans
    rw [mesh_degree,add_comm]
    exact Nat.add_le_add_right hf _


end
section
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track dx chain coeff_dx)
variable {P Q : Four k}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def tangent (G : Poly k) := dx G + «X» 1 * pderiv 0 G
def edge (P Q : Four k) := tangent (embed k P) - «X» 1 * tangent (embed k Q)
def climb (P Q : Four k) (j : ℕ) (G : Poly k) :=
  embed k Q * tangent G + edge P Q * pderiv 1 G - (j : Poly k) * tangent (embed k Q) * G
def slope (P Q : Four k) : ℕ → Poly k
  | 0 => «X» 1
  | j+1 => climb P Q j (slope P Q j)

theorem along (y : Polynomial k) (s t : k) (G : Poly k) :
    (track y s t G).derivative = track y s t (tangent G) +
      y.derivative.derivative * track y s t (pderiv 1 G) := by
  rw [chain]
  simp only [tangent,map_add,map_mul,track,eval_X]
  rfl

theorem plain (y : Polynomial k) (s t : k) (P : Four k) :
    track y s t (embed k P) = applyTo y s t P := eval_embed ..
theorem straight (y : Polynomial k) (s t : k) (P : Four k) :
    track y s t (tangent (embed k P)) = (applyTo y s t P).derivative := by
  have hv : degreeOf 1 (embed k P)=0 := Nat.eq_zero_of_le_zero (degree_embed P 1)
  have hp : pderiv 1 (embed k P) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm hv)
  rw [←plain,along,hp,map_zero,mul_zero,add_zero]

theorem edge_eq {y : Polynomial k} {s t : k}
    (he : applyTo y s t P=applyTo y s t Q*y.derivative) :
    track y s t (edge P Q) = applyTo y s t Q*y.derivative.derivative := by
  have hv : track y s t («X» 1)=y.derivative := by simp [track]
  rw [edge,map_sub,map_mul,hv,straight,straight,he,Polynomial.derivative_mul]
  ring

theorem chain_scale (b f : Polynomial k) (j : ℕ) :
    b*(b^j*f).derivative-j*b.derivative*(b^j*f) = b^(j+1)*f.derivative := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.derivative_mul,Polynomial.derivative_pow,Nat.succ_sub_one,map_natCast,pow_succ,pow_succ]
    ring

theorem slope_eq {y : Polynomial k} {s t : k} (j : ℕ)
    (he : applyTo y s t P=applyTo y s t Q*y.derivative) :
    track y s t (slope P Q j) = applyTo y s t Q^j * (Polynomial.derivative^[j] y.derivative) := by
  induction j with
  | zero => simp [slope,track]
  | succ j ih =>
    have hh := along y s t (slope P Q j)
    rw [ih] at hh
    rw [slope,climb,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,map_natCast,plain,
      edge_eq he,straight,ih,Function.iterate_succ_apply',←chain_scale,hh]
    ring

end
section
variable {G H : Poly k} {a b c u v w : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem extend (h : limited a b c G) (f : a≤u) (g : b≤v) (t : c≤w) :
    limited u v w G := by intro m hm; have := h m hm;omega
theorem plus (h : limited a b c G) (l : limited a b c H) : limited a b c (G+H) :=
  fun m hm => (Finset.mem_union.mp (support_add hm)).elim (h m) (l m)

theorem times (h : limited a b c G) (l : limited u v w H) : limited (a+u) (b+v) (c+w) (G*H) := by
  intro m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  have := h x hx
  have := l y hy
  simp only [Finsupp.add_apply]
  omega

theorem scalar (x : Polynomial k) : limited 0 0 0 (C x : Poly k) := by
  intro u hu
  have h₀ : u=0 := by
    by_contra hf
    apply mem_support_iff.mp hu
    simp [coeff_C,Ne.symm hf]
  subst u
  simp

theorem times_pow (h : limited a b c G) (j : ℕ) : limited (j*a) (j*b) (j*c) (G^j) := by
  induction j with
  | zero => simpa using scalar (1 : Polynomial k)
  | succ j ih => simpa only [pow_succ,Nat.succ_mul] using times ih h

theorem speed : limited 1 1 0 («X» 1 : Poly k) := by
  intro u hu
  have : u=Finsupp.single 1 1 := by simpa [support_X] using hu
  subst u
  simp [Finsupp.single_apply]

theorem embed_height (h : degreeOf 1 P≤a) (ht : degreeOf 2 P≤b) (hs : degreeOf 3 P≤b) :
    limited a 0 b (embed k P) := by
  intro u hu
  have h' (i : Fin 4) := (monomial_le_degreeOf i hu).trans (degree_embed P i)
  have ha : u 0≤a := (h' 0).trans h
  have hb : u 1≤0 := h' 1
  exact ⟨by omega,hb,(h' 2).trans ht,(h' 3).trans hs⟩

theorem partial_mem {i : Fin 4} {u : Fin 4 →₀ ℕ}
    (hu : u ∈ (pderiv i G).support) :
    u + Finsupp.single i 1 ∈ G.support := by
  by_contra h
  exact mem_support_iff.mp hu (by rw [coeff_pderiv,notMem_support_iff.mp h];simp)

theorem glide (h : limited a b c G) : limited a (b+1) c (tangent G) := by
  apply plus
  · intro u hu
    have hv : u ∈ G.support := by
      by_contra he
      exact mem_support_iff.mp hu (by rw [coeff_dx,notMem_support_iff.mp he,map_zero])
    have := h u hv
    omega
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have hp := h _ (partial_mem hy)
  have hq := speed _ hx
  simp [Finsupp.single_apply] at hp
  simp only [Finsupp.add_apply]
  omega

theorem d_speed (h : limited (a+1) (b+1) c G) : limited a b c (pderiv 1 G) := by
  intro u hu
  have hv := h _ (partial_mem hu)
  simp [Finsupp.single_apply] at hv
  omega

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
structure Shape (P Q : Four k) (a : ℕ) : Prop where
  m : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P
  n : Aster71.Plane.QuadTaylor.Euler.Simple.narrow Q
  y : degreeOf 1 P≤a+1
  y' : degreeOf 1 Q≤a

variable {a : ℕ}
theorem Shape.left (h : Shape P Q a) : limited (a+1) 0 1 (embed k P) :=
  embed_height h.y h.m.1 h.m.2
theorem Shape.right (h : Shape P Q a) : limited a 0 1 (embed k Q) :=
  embed_height h.y' h.n.1 h.n.2

theorem Shape.edge_height (h : Shape P Q a) : limited (a+1) 2 1 (edge P Q) := by
  apply slim_sub
  · exact extend (glide h.left) le_rfl Dp le_rfl
  exact extend (times speed (glide h.right)) (by omega) Dp le_rfl

theorem Shape.slope_height (h : Shape P Q a) (j : ℕ) :
    limited (j*a+1) (j+1) j (slope P Q j) := by
  induction j with
  | zero => simpa [slope] using (speed (k:=k))
  | succ j ih =>
    rw [slope,climb,Nat.succ_mul]
    apply slim_sub
    · apply plus
      · exact extend (times h.right (glide ih)) (by omega) (by omega) (by omega)
      exact extend (times h.edge_height (d_speed ih)) (by omega) (by omega) (by omega)
    have hj : limited 0 0 0 (j : Poly k) := by simpa using scalar (j : Polynomial k)
    exact extend (times (times hj (glide h.right)) ih) (by omega) (by omega) (by omega)

end
section
variable {a j m u v w : ℕ} {Δ : Finset ι} {E : Space Γ k}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
def valAt (g : ι → Polynomial k) (S T : ι→k) (Q : Four k) (z : ι) :=
  applyTo (g z) (S z) (T z) Q

structure Chart (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (P Q : Four k) (a : ℕ) : Prop extends Shape P Q a where
  eq : ∀ z∈Γ,applyTo (g z) (S z) (T z) P=valAt g S T Q z*(g z).derivative
  ne : ∀ z∈Γ,valAt g S T Q z≠0

end
section
def legal (g : ι→Polynomial k) (S T : ι→k) (Q : Four k) (a D B L R j : ℕ)
    (I : Finset κ) (site : κ→k) (n s : ℕ) (E : Space Γ k) : Prop :=
  (∀ f∈E, (∀ z:↥Γ,(f z).natDegree≤R ∧ mesh I site n ∣ f z) ∧
    ∃ G : Poly k, limited (D+j*a) (B-j) (L+j) G ∧
      ∀ z:↥Γ, valAt g S T Q z.val^j*(mesh I site s*f z)=see g S T G z.val) ∧
  ∀ f∈E, ∀ G : Poly k, limited D B L G →
    (∀ z:↥Γ, mesh I site s*f z=see g S T G z.val) → f=0

theorem base_frame : legal g S T Q a D B L R 0 I site n s (Γ:=Γ) ⊥ := by
  constructor
  · intro f hf
    rw [Submodule.mem_bot] at hf
    subst f
    refine ⟨?_,0,?_,?_⟩ <;> simp [limited,see]
  exact fun f hf _ _ _ => (Submodule.mem_bot k).mp hf

def free (P Q : Four k) (X₀ : Polynomial k) (j : ℕ) (H : Poly k) : Prop :=
  ∀ F : Poly k, law P Q ∣ C X₀ * H * slope P Q j - embed k Q * F → H=0

def extra (g : ι → Polynomial k) (X₀ : Polynomial k) (j : ℕ) (S T : ι→k) :
    Poly k →ₗ[k] (↥Γ → Polynomial k) where
  toFun H z := X₀ * see g S T H z.val * (Polynomial.derivative^[j] (g z.val).derivative)
  map_add' := by intros;funext z;simp [see,mul_add,add_mul]
  map_smul' := by
    intro c H;funext z
    simp only [see,RingHom.id_apply,Pi.smul_apply]
    rw [show c • H=C (pc c)*H from ?_]
    · rw [map_mul,eval_C,Polynomial.smul_eq_C_mul]
      ring
    rw [←smul_eq_C_mul]
    apply MvPolynomial.ext
    intro u
    rw [coeff_smul,coeff_smul,Polynomial.smul_eq_C_mul,smul_eq_mul]

end
section
structure Step (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (P Q : Four k)
    (a D B L R j : ℕ) (I : Finset κ) (site : κ→k) (n s : ℕ) (H : Poly k) : Prop where
  order : 2*j+1≤B
  size : limited (D-1) (B-(2*j+1)) L H
  bound : ∀ z:↥Γ, n*I.card+(see g S T H z.val).natDegree+(g z.val).natDegree≤R
  sep : free P Q (mesh I site s * mesh I site n) j H
variable {H : Poly k}

def piece (P Q : Four k) (X₀ : Polynomial k) (j : ℕ) (H : Poly k) :=
  C X₀ * H * slope P Q j

theorem Step.piece_fit (hc : Chart Γ g S T P Q a) (hd : 1≤D)
    (h : Step Γ g S T P Q a D B L R j I site n s H) :
    limited (D+j*a) (B-j) (L+j) (piece P Q (mesh I site s * mesh I site n) j H) := by
  have := h.order
  exact extend (times (times (scalar _) h.size) (hc.slope_height _)) (by omega)
    (by omega) (by omega)

theorem eval_extra (hc : Chart Γ g S T P Q a) (H : Poly k) (j : ℕ) (z : ↥Γ) :
    valAt g S T Q z.val^j*(mesh I site s*extra (Γ:=Γ) g (mesh I site n) j S T H z) =
      see g S T (piece P Q (mesh I site s * mesh I site n) j H) z.val := by
  have ht : see g S T (slope P Q j) z.val =
      valAt g S T Q z.val^j*(Polynomial.derivative^[j] (g z.val).derivative) :=
    slope_eq j (hc.eq z.val z.property)
  change _ * (_ * (mesh I site n*see g S T H z.val*(_)))=_
  unfold piece see
  unfold see at ht
  rw [map_mul,map_mul,eval_C,ht]
  ring

private theorem derivative_le (j : ℕ) (y : Polynomial k) :
    (Polynomial.derivative^[j] y.derivative).natDegree ≤ y.natDegree := by
  induction j with
  | zero => exact (Polynomial.natDegree_derivative_le y).trans (Nat.sub_le ..)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans ih)

theorem Step.small (h : Step Γ g S T P Q a D B L R j I site n s H) (z:↥Γ) :
    let f := extra (Γ:=Γ) g (mesh I site n) j S T H z
    f.natDegree≤R ∧ mesh I site n ∣ f := by
  change (mesh I site n*see g S T H z.val*(Polynomial.derivative^[j] (g z.val).derivative)).natDegree≤R ∧
    mesh I site n ∣ mesh I site n*see g S T H z.val*(Polynomial.derivative^[j] (g z.val).derivative)
  refine ⟨?_,dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
  apply (Polynomial.natDegree_mul_le ..).trans
  apply (Nat.add_le_add (Polynomial.natDegree_mul_le ..) (derivative_le ..)).trans
  rw [mesh_degree]
  exact h.bound z

end
end
section
variable {U : Type} [CommRing U] {φ : Four k →+* U}
open Cubic.Grid.Arc (vel_zero vel_deriv veldeg)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
def photo (φ : Four k →+* U) : Poly k →+* Polynomial U :=
  (Polynomial.mapRingHom φ).comp (velocity k).toRingHom

theorem photo_embed (P : Four k) : photo φ (embed k P)=pc (φ P) := by
  rw [←from_C]
  simp [photo]

theorem photo_x : photo φ («X» 1)=px := by
  rw [←from_X]
  simp [photo]

theorem photo_C (x : Polynomial k) : photo φ (C x)=pc (φ (Cramer.base k x)) := by
  rw [←embed_base]
  exact photo_embed ..

theorem photo_diff (G : Poly k) :
    photo φ (pderiv 1 G)=(photo φ G).derivative := by
  simp [photo,vel_deriv,Polynomial.derivative_map]

theorem photo_degree (G : Poly k) :
    (photo φ G).natDegree≤degreeOf 1 G := by
  change ((velocity k G).map φ).natDegree≤_
  exact (Polynomial.natDegree_map_le).trans (veldeg G).le

theorem partial_embed (P : Four k) : pderiv 0 (embed k P) = embed k (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [embed]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,pderiv_mul,pderiv_mul,hp]
    fin_cases i <;> simp [embed,pderiv_X]

theorem photo_tangent (φ : Four k →+* U) (P : Four k) :
    ∃ c : U, photo φ (tangent (embed k P)) = pc c + px*pc (φ (pderiv 1 P)) := by
  have h₀ : degreeOf 1 (dx (embed k P))=0 :=
    Nat.eq_zero_of_le_zero ((Cubic.Grid.Arc.dx_bound ..).trans (degree_embed P 1))
  rw [tangent,map_add,map_mul,photo_x,partial_embed,photo_embed,vel_zero h₀,photo_embed]
  exact ⟨_,rfl⟩

theorem photo_climb (hq : φ Q=0) (P : Four k) (j : ℕ) :
    ∃ c d : U, let B := pc c+px*pc (φ (pderiv 1 Q))
               let v := pc d+px*pc (φ (pderiv 1 P))
               let F := photo φ (slope P Q j)
               photo φ (slope P Q (j+1)) =
                  (v-px*B)*F.derivative - (j : Polynomial U)*B*F := by
  obtain ⟨c,hc⟩ := photo_tangent φ Q
  obtain ⟨d,hd⟩ := photo_tangent φ P
  refine ⟨c,d,?_⟩
  simp only [slope,climb,edge,map_add,map_sub,map_mul,map_natCast,photo_embed,photo_diff,
    photo_x,hq,map_zero,zero_mul,zero_add,hc,hd]

end
section
private theorem peak (c d t b : U) (F : Polynomial U) (h : F.natDegree≤j+1) :
    ((pc d+px*pc t-px*(pc c+px*pc b))*F.derivative -
         (j : Polynomial U)*(pc c+px*pc b)*F).coeff (j+2) =
    -(((2*j+1:ℕ):U)*b*F.coeff (j+1)) := by
  have h₁ : F.derivative.coeff (j+1)=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_derivative_le F).trans_lt (by omega))
  have h₂ : F.derivative.coeff (j+2)=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_derivative_le F).trans_lt (by omega))
  have h₃ : F.coeff (j+2)=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [←map_natCast (pc : U →+* Polynomial U)]
  simp only [sub_mul,add_mul,mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,h₁,h₂,h₃]
  rw [Polynomial.coeff_derivative]
  push_cast
  ring

theorem projected_size (hc : Shape P Q a) (j : ℕ) :
    (photo φ (slope P Q j)).natDegree ≤ j+1 :=
  (photo_degree _).trans (((size_iff _ _ _ _).mp (hc.slope_height j)).2.1)

theorem projected_unit [CharP k 2130706433] (hc : Shape P Q a)
    (hq : φ Q=0) (hb : IsUnit (φ (pderiv 1 Q))) (hj : 2*j≤2130706433) :
    IsUnit ((photo φ (slope P Q j)).coeff (j+1)) := by
  induction j with
  | zero => simp [slope,photo_x]
  | succ j ih =>
    have hi:=ih (by omega)
    obtain ⟨c,d,h⟩ := photo_climb hq P j
    dsimp only at h
    rw [h,peak _ _ _ _ _ (projected_size hc j)]
    have hv : ((2*j+1:ℕ):k)≠0 := by
      intro hj'
      have := Nat.le_of_dvd (by omega : 0<2*j+1) ((CharP.cast_eq_zero_iff k 2130706433 _).mp hj')
      omega
    have hu : IsUnit ((2*j+1:ℕ):U) := by
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hv).map (φ.comp C)
    exact ((hu.mul hb).mul hi).neg

theorem remove {G H : Polynomial U} (hg : G.natDegree≤j)
    (hu : IsUnit (G.coeff j)) (he : H*G=0) : H=0 := by
  have hh:=Polynomial.coeff_mul_add_eq_of_natDegree_le (f:=H) le_rfl hg
  rw [he,Polynomial.coeff_zero] at hh
  have hp : H.coeff H.natDegree=0 := hu.mul_left_inj.mp (hh.symm.trans (zero_mul _).symm)
  exact Polynomial.leadingCoeff_eq_zero.mp hp

end
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
theorem split_speed {G : Poly k} (h : limited D (B+1) L G) :
    ∃ H K : Poly k, limited D 0 L H ∧ limited (D-1) B L K ∧ G=H+K*«X» 1 := by
  rw [G.as_sum]
  apply Finset.sum_induction _ (fun W : Poly k =>
    ∃ H K : Poly k, limited D 0 L H ∧ limited (D-1) B L K ∧ W=H+K*«X» 1)
  · rintro _ _ ⟨h,k,hh,hk,rfl⟩ ⟨p,q,hp,hq,rfl⟩
    exact ⟨h+p,k+q,plus hh hp,plus hk hq,by ring⟩
  · exact ⟨0,0,by simp [limited]⟩
  intro u hu
  have ha := h u hu
  by_cases he : u 1=0
  · refine ⟨_,0,?_,by simp [limited],(show monomial u (G.coeff u) =
      monomial u (G.coeff u) + 0*«X» 1 by simp)⟩
    intro v hv
    obtain rfl:=mem_singleton.mp (support_monomial_subset hv)
    exact ⟨ha.1,he.le,ha.2.2⟩
  let t := Finsupp.single (1:Fin 4) (1:ℕ)
  have ht : t≤u := by
    intro i
    by_cases hi : i=1
    · subst i;simp [t];omega
    simp [t,Finsupp.single_eq_of_ne hi]
  refine ⟨0,monomial (u-t) (G.coeff u),by simp [limited],?_,?_⟩
  · intro v hv
    obtain rfl:=mem_singleton.mp (support_monomial_subset hv)
    simp [t,Finsupp.single_apply]
    omega
  rw [zero_add,←pow_one («X» 1),X_pow_eq_monomial,monomial_mul_monomial,
    tsub_add_cancel_of_le ht,mul_one]

theorem Chart.trade (hc : Chart Γ g S T P Q a) (hd : 1≤D) {G : Poly k}
    (h : limited D (B+1) L G) : ∃ H : Poly k, limited (D+a) B (L+1) H ∧
        ∀ z∈Γ,valAt g S T Q z*see g S T G z=see g S T H z := by
  obtain ⟨U,V,hu,hv,rfl⟩ := split_speed h
  refine ⟨U*embed k Q + V*embed k P,plus (extend (times hu hc.right) le_rfl
    (by omega) le_rfl) (extend (times hv hc.left) (by omega) (by omega) le_rfl),?_⟩
  intro z hz
  have he:=hc.eq _ hz
  simp only [see,map_add,map_mul,eval_X,eval_embed,he]
  change valAt g S T Q z * (_ + _ * (g z).derivative) =
    _ * valAt g S T Q z + _
  ring

end
section
theorem Chart.move (hc : Chart Γ g S T P Q a) (hd : 1≤D)
    (hj : j≤B) {G : Poly k} (h : limited D B L G) :
    ∃ H : Poly k, limited (D+j*a) (B-j) (L+j) H ∧
        ∀ z∈Γ,valAt g S T Q z^j*see g S T G z=see g S T H z := by
  induction j with
  | zero => exact ⟨G,by simpa using h,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,he⟩ := ih (by omega)
    have ht : limited (D+j*a) (B-(j+1)+1) (L+j) U := by
      rwa [show B-(j+1)+1=B-j by omega]
    obtain ⟨V,hv,hx⟩ := hc.trade (by omega) ht
    refine ⟨V,extend hv (by rw [Nat.succ_mul];omega) le_rfl (by omega),?_⟩
    intro z hz
    rw [←hx _ hz,←he _ hz,pow_succ']
    ring

theorem Chart.current (hc : Chart Γ g S T P Q a)
    (h : Data Γ g S T I site value (law P Q) δ 1 N μ)
    (w : Room δ 1 (D+j*a) (B-j) (L+j)) (hd : 1≤D)
    (hh : legal g S T Q a D B L R j I site n s E) (hf : Module.Finite k E)
    (hw : m≤finrank k E) :
    Current Γ g S T I site value D B L n s R m (gap δ 1 (D+j*a) (B-j) (L+j)) := by
  obtain ⟨Δ,hΔ,hk,_,hs⟩ := h.picked w
  refine ⟨Δ,hΔ,hk,E,hf,hw,?_,?_⟩
  · intro f hf z
    have hx := (hh.1 _ hf).1 z
    exact ⟨hx.1,fun i hi _ => (mesh_div hi n).trans hx.2⟩
  intro h₀ f he G hG heq
  have := w.b
  obtain ⟨U,hu,ev⟩ := hc.move hd (by omega : j≤B) hG
  obtain ⟨V,hv,ev'⟩ := (hh.1 f he).2
  have es (z) : see g S T (V-U) z=see g S T V z-see g S T U z := map_sub _ _ _
  specialize hs _ (slim_sub hv hu) (by
    intro z hz
    rw [es,←ev _ (h₀ hz),←ev' ⟨z,h₀ hz⟩,heq ⟨z,hz⟩,sub_self])
  have ha (z:↥Γ) : mesh I site s*f z=see g S T G z.val := by
    apply mul_left_cancel₀ (pow_ne_zero j (hc.ne _ z.property))
    rw [ev _ z.property,ev']
    exact sub_eq_zero.mp ((es z.val).symm.trans (hs _ z.property))
  have hf' := hh.2 f he G hG ha
  refine ⟨hf',fun z hz => ?_⟩
  have eh : mesh I site s*f ⟨z,hz⟩ = see g S T G z := ha ⟨z,hz⟩
  rw [←eh,hf',Pi.zero_apply,mul_zero]

end
end
section
variable {U : Type} [CommRing U] {φ : Four k →+* U}
open Cubic.Grid.Arc (vel_zero vel_deriv veldeg)
variable {V : Type} [AddCommGroup V] [Module k V] {b : V →ₗ[k] Four k} {ℓ : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
def staves (b : V →ₗ[k] Four k) (ℓ : ℕ) : (Fin ℓ → V) →ₗ[k] Poly k where
  toFun f := ∑ i : Fin ℓ, embed k (b (f i))*«X» 1^i.val
  map_add' := by intros;simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,map_smul,smul_sum,RingHom.id_apply]
    apply sum_congr rfl
    intro i _
    rw [smul_eq_C_mul,map_mul]
    have he : embed k (C c)=C (pc c) := by simp [embed]
    rw [he,mul_assoc,←smul_eq_C_mul]
    apply MvPolynomial.ext
    intro u
    rw [coeff_smul,coeff_smul,Polynomial.smul_eq_C_mul,smul_eq_mul]

theorem staves_image (f : Fin ℓ → V) (i : Fin ℓ) :
    (photo φ (staves b ℓ f)).coeff i.val=φ (b (f i)) := by
  change (photo φ (∑ r:Fin ℓ,embed k (b (f r))*«X» 1^r.val)).coeff i.val=_
  rw [map_sum,Polynomial.finsetSum_coeff]
  simp only [map_mul,map_pow,photo_embed,photo_x,Polynomial.coeff_C_mul_X_pow]
  rw [Fintype.sum_eq_single i]
  · simp
  intro r hr
  simp [show i.val≠r.val from fun h => hr (Fin.ext h.symm),
    show r.val≠i.val from fun h => hr (Fin.ext h)]

theorem staves_test (hin : ∀ v, φ (b v)=0 → v=0) (f : Fin ℓ → V)
    (h : photo φ (staves b ℓ f)=0) : f=0 := by
  funext i
  apply hin
  rw [←staves_image f i,h,Polynomial.coeff_zero]

theorem staves_injective (hin : ∀ v, φ (b v)=0 → v=0) (ℓ : ℕ) :
    Function.Injective (staves b ℓ) := by
  intro f g h
  apply sub_eq_zero.mp
  exact staves_test hin _ (by rw [map_sub,h,sub_self,map_zero])

theorem code_free [CharP k 2130706433] (hc : Shape P Q a) (hp : φ P=0) (hq : φ Q=0)
    (hb : IsUnit (φ (pderiv 1 Q))) {X₀ : Polynomial k}
    (hx : IsUnit (φ (Cramer.base k X₀))) (hin : ∀ v, φ (b v)=0 → v=0)
    (hj : 2*j≤2130706433) (f : Fin ℓ → V) : free P Q X₀ j (staves b ℓ f) := by
  intro F h
  have ht:=map_dvd (photo φ) h
  rw [law_eq,map_sub,map_mul,photo_embed,photo_embed,hp,hq,map_zero,zero_mul,sub_zero,
    zero_dvd_iff,map_sub,map_mul,map_mul,map_mul,photo_embed,hq,map_zero,zero_mul,sub_zero,
    photo_C] at ht
  have hv := remove (projected_size hc j) (projected_unit hc hq hb hj) ht
  have hz : photo φ (staves b ℓ f)=0 :=
    (hx.map (pc : U→+*Polynomial U)).mul_right_inj.mp (hv.trans (mul_zero _).symm)
  rw [staves_test hin f hz,map_zero]

end
section
structure Section (φ : Four k →+* U) (b : V →ₗ[k] Four k) (a L u : ℕ) : Prop where
  inj : ∀ x,φ (b x)=0 → x=0
  xs : ∀ x,degreeOf 0 (b x)≤u
  ys : ∀ x,degreeOf 1 (b x)≤a
  ls : ∀ x,degreeOf 2 (b x)≤L
  rs : ∀ x,degreeOf 3 (b x)≤L

theorem apply_bound (s t : k) {y : Polynomial k}
    (hx : degreeOf 0 P≤u) (hy : degreeOf 1 P≤a) (hd : y.natDegree≤N) :
    (applyTo y s t P).natDegree≤u+N*a := by
  rw [P.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx'
  have h₀:=(monomial_le_degreeOf 0 hx').trans hx
  have h₁:=(monomial_le_degreeOf 1 hx').trans hy
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  simp only [applyTo,map_mul,map_pow,eval₂Hom_X',eval₂Hom_C,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  refine (Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add le_rfl
    ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add
      ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (Polynomial.natDegree_mul_le ..)
       le_rfl)) le_rfl))).trans ?_)
  change (pc (P.coeff x)).natDegree + (((((px:Polynomial k)^x 0).natDegree + (y^x 1).natDegree) +
    (pc s ^ x 2).natDegree) + (pc t ^ x 3).natDegree) ≤ _
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X,Polynomial.natDegree_C,
    mul_one,mul_zero,zero_add,add_zero]
  rw [mul_comm (x 1)]
  exact Nat.add_le_add h₀ (Nat.mul_le_mul hd h₁)

theorem Section.size (h : Section φ b a L u) (f : Fin ℓ → V) :
    limited (a+(ℓ-1)) (ℓ-1) L (staves b ℓ f) := by
  change limited _ _ _ (∑ i : Fin ℓ, embed k (b (f i))*«X» 1^i.val)
  apply Finset.sum_induction _ (limited (a+(ℓ-1)) (ℓ-1) L)
  · exact fun _ _ => plus
  · simp [limited]
  intro i _
  exact extend (times (embed_height (h.ys _) (h.ls _) (h.rs _))
    (times_pow speed i.val)) (by simp;omega) (by simp;omega) (by simp)

theorem Section.weight (h : Section φ b a L u) (f : Fin ℓ → V) (z : ι)
    (hd : (g z).natDegree≤N) :
    (see g S T (staves b ℓ f) z).natDegree≤u+N*(a+(ℓ-1)) := by
  let y:=g z
  change (track y (S z) (T z) (∑ i:Fin ℓ,embed k (b (f i))*«X» 1^i.val)).natDegree≤_
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  have hx : track y (S z) (T z) («X» 1)=y.derivative := by simp [track]
  rw [map_mul,map_pow,hx,plain,mul_add,←add_assoc]
  have hy : y.derivative.natDegree ≤ N :=
    (Polynomial.natDegree_derivative_le y).trans ((Nat.sub_le ..).trans hd)
  apply (Polynomial.natDegree_mul_le ..).trans
  refine Nat.add_le_add (apply_bound _ _ (h.xs _) (h.ys _) hd) ?_
  rw [Polynomial.natDegree_pow,mul_comm]
  exact Nat.mul_le_mul hy (by omega)

end
end
section
variable {H G : Poly k} {f : ↥Γ→Polynomial k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem detach (hc : Chart Γ g S T P Q a) (hd : 1≤D)
    (ht : Cuts Γ g S T (law P Q) (D+(j+1)*a) B (L+(j+1)))
    (h : legal g S T Q a D B L R j I site n s E)
    (hh : Step Γ g S T P Q a D B L R (j+1) I site n s H)
    (hf : f∈E) (hG : limited D B L G)
    (he : ∀ z:↥Γ,mesh I site s*(f+extra (Γ:=Γ) g (mesh I site n) (j+1) S T H) z =
                    see g S T G z.val) : H=0 := by
  obtain ⟨U,hU,hu⟩ := (h.1 f hf).2
  apply hh.sep (embed k Q ^ j * G - U)
  apply ht
  · apply slim_sub
    · have := hh.order
      exact extend (hh.piece_fit hc hd) le_rfl (by omega) le_rfl
    have hm : limited (D+j*a) B (L+j) (embed k Q ^ j * G) :=
      extend (times (times_pow hc.right j) hG) (by omega) (by omega) (by omega)
    exact extend (times hc.right (slim_sub hm (extend hU le_rfl (Nat.sub_le ..) le_rfl))) (by rw [Nat.succ_mul];omega)
      (by omega) (by omega)
  intro z hz
  let z' : ↥Γ := ⟨z,hz⟩
  have hx:=he z'
  rw [Pi.add_apply] at hx
  have hp:=eval_extra (I:=I) (site:=site) (s:=s) (n:=n) hc H (j+1) z'
  have hu' := hu z'
  have hn : see g S T (embed k Q) z'.val=valAt g S T Q z'.val := plain ..
  change see g S T (piece P Q (mesh I site s * mesh I site n) (j+1) H -
    embed k Q*(embed k Q^j*G-U)) z'.val=0
  unfold see at *
  rw [map_sub,map_mul,map_sub,map_mul,map_pow,hn,←hu',←hp,←hx,pow_succ]
  ring

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
private theorem both {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module.Finite k M] [Module.Finite k N] :
    finrank k (M × N) = finrank k M+finrank k N := Module.finrank_prod
private theorem inj' {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (J : M →ₗ[k] N) (h : ∀ f,J f=0 → f=0) : Function.Injective J :=
  (injective_iff_map_eq_zero J).mpr h

theorem advance (hc : Chart Γ g S T P Q a) (hd : 1≤D)
    (ht : Cuts Γ g S T (law P Q) (D+(j+1)*a) B (L+(j+1)))
    (h : legal g S T Q a D B L R j I site n s E) [Module.Finite k E]
    {V : Submodule k (Poly k)} [Module.Finite k V]
    (hv : ∀ H∈V, Step Γ g S T P Q a D B L R (j+1) I site n s H) :
    ∃ E' : Space Γ k, Module.Finite k E' ∧ finrank k E+finrank k V=finrank k E' ∧
      legal g S T Q a D B L R (j+1) I site n s E' := by
  let M := extra (Γ:=Γ) g (mesh I site n) (j+1) S T
  let J : (E × V) →ₗ[k] (↥Γ → Polynomial k) :=
    { toFun f := f.1.val + M f.2.val
      map_add' := by intros;simp;abel
      map_smul' := by intros;simp [smul_add] }
  have hi : Function.Injective J := by
    refine inj' (k:=k) (M:=E × V) (N:=↥Γ→Polynomial k) J ?_
    intro f hf
    have hx : f.1.val + M f.2.val = 0 := hf
    have hz : f.2.val=0 := detach hc hd ht h (hv _ f.2.property) f.1.property
      (G:=0) (by simp [limited]) (by
        intro z
        change mesh I site s*(f.1.val+M f.2.val) z=_
        rw [hx];simp [see])
    simp only [hz,map_zero,add_zero] at hx
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hz)
  refine ⟨LinearMap.range J,inferInstance,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    exact (both (k:=k) (M:=E) (N:=V)).symm
  · rintro _ ⟨⟨f,H⟩,rfl⟩
    obtain ⟨hh,U,hU,hu⟩ := h.1 _ f.property
    let T₀ := piece P Q (mesh I site s * mesh I site n) (j+1) H.val
    have hb:=hv _ H.property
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
  rintro _ ⟨⟨f,H⟩,rfl⟩ G hG he
  have hz := detach hc hd ht h (hv _ H.property) f.property hG he
  change f.val+M H.val=0
  change ∀ z:↥Γ,mesh I site s*(f.val+M H.val) z=_ at he
  rw [hz,map_zero,add_zero] at he ⊢
  exact h.2 f.val f.property G hG he

end
section
variable {U : Type} [CommRing U] {φ : Four k →+* U}
open Cubic.Grid.Arc (vel_zero vel_deriv veldeg)
variable {V : Type} [AddCommGroup V] [Module k V] {b : V →ₗ[k] Four k} {ℓ : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def Supply (P Q : Four k) (X₀ : Polynomial k) (a L N m : ℕ) : Prop :=
  ∃ (U : Type) (_ : CommRing U) (φ : Four k →+* U),
    φ P=0 ∧ φ Q=0 ∧ IsUnit (φ (pderiv 1 Q)) ∧ IsUnit (φ (Cramer.base k X₀)) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V),
        m*(L+1)^2 ≤ finrank k V ∧ ∃ b : V →ₗ[k] Four k, Section φ b a L (2*N)

variable [CharP k 2130706433]
theorem Supply.layer (hs : Supply P Q (mesh I site s * mesh I site n) a L N m)
    (hc : Chart Γ g S T P Q a) (hd : B+a≤D)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 1≤j) (hj' : 2*j+1≤B) (hB : B≤2130706433) :
    ∃ W : Submodule k (Poly k), Module.Finite k W ∧
      (B-2*j)*(m*(L+1)^2)≤finrank k W ∧
      ∀ H∈W,Step Γ g S T P Q a D B L R j I site n s H := by
  obtain ⟨U,hi,φ,hp,hq,hb,hx,V,hv,hm,hf,hl,b,ha⟩:=hs
  let ℓ := B-2*j
  have h₀ : a+(ℓ-1)+3≤D := by unfold ℓ;omega
  have h₁ : n*I.card+(2*N+N*(a+(ℓ-1)))+N≤R := by
    have h₂:=Nat.mul_le_mul_left N h₀
    rw [Nat.mul_add N _ 3] at h₂
    rw [mul_comm n]
    omega
  refine ⟨LinearMap.range (staves b ℓ),inferInstance,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (staves_injective ha.inj ℓ),
      Module.finrank_pi_fintype k (M:=fun _ : Fin ℓ => V),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_left _ hl
  rintro _ ⟨f,rfl⟩
  refine ⟨hj',extend (ha.size f) (by omega) (by unfold ℓ;omega) le_rfl,?_,
    code_free hc.toShape hp hq hb hx ha.inj (by omega) f⟩
  intro z
  exact (Nat.add_le_add (Nat.add_le_add_left (ha.weight f z.val (hu _ z.property)) _)
    (hu _ z.property)).trans h₁

end
section
variable [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem Supply.fund (hs : Supply P Q (mesh I site s * mesh I site n) a L N m)
    (hc : Chart Γ g S T P Q a) (hd : B+a≤D)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 2*j+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+j*a) B (L+j)) :
    ∃ E : Space Γ k, Module.Finite k E ∧
      j*(B-j-1)*(m*(L+1)^2)≤finrank k E ∧ legal g S T Q a D B L R j I site n s E := by
  induction j with
  | zero => exact ⟨⊥,inferInstance,by simp,base_frame⟩
  | succ j ih =>
    have ht' : Cuts Γ g S T (law P Q) (D+j*a) B (L+j) := by
      intro G hg
      exact ht G (extend hg (by rw [Nat.succ_mul];omega) le_rfl (by omega))
    obtain ⟨E,hE,he,hh⟩:=ih (by omega) ht'
    obtain ⟨V,hv,hl,hV⟩:=hs.layer hc hd hr hu (by omega : 1≤j+1) hj hB
    letI : Module.Finite k E := hE
    letI : Module.Finite k V := hv
    obtain ⟨E',hf,ha,h'⟩:=advance hc (by omega) ht hh hV
    refine ⟨E',hf,?_,h'⟩
    rw [←ha]
    have hnum : (j+1)*(B-(j+1)-1) = j*(B-j-1)+(B-2*(j+1)) := by
      have hx : B-j-1=B-(j+1)-1+1 := by omega
      rw [hx,mul_add,add_mul]
      omega
    rw [hnum,add_mul]
    exact Nat.add_le_add he hl

theorem Supply.current (hs : Supply P Q (mesh I site s * mesh I site n) a L N m)
    (hc : Chart Γ g S T P Q a) (h : Data Γ g S T I site value (law P Q) (a+1) 1 N μ)
    (hd : B+a≤D) (hl : 1≤L) (hr : N*D + I.card*n ≤ R)
    (hj : 2*j+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+j*a) B (L+j)) :
    Current Γ g S T I site value D B L n s R (j*(B-j-1)*(m*(L+1)^2))
       (gap (a+1) 1 (D+j*a) (B-j) (L+j)) := by
  obtain ⟨E,hE,he,hh⟩ := hs.fund hc hd hr h.height hj hB ht
  exact hc.current h ⟨by omega,by omega,by omega,by omega,by omega⟩ (by omega) hh hE he

end
end
end
section
variable {gain cost : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
structure Test (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (I : Finset κ)
    (site value : κ→k) (D B L n s R : ℕ)
    («Y» E : Space Γ k) (Δ : Finset ι) (hΔ : Δ ⊆ Γ) : Prop where
  size : ∀ f∈E, ∀ z : ↥Γ, (f z).natDegree ≤ R ∧
    ∀ i∈I,(g z.val).eval (site i)=value i → (px-pc (site i))^n ∣ f z
  clear : ∀ f∈E, ∀ G : Poly k, limited D B L G →
    (∀ z : ↥Δ, mesh I site s*f ⟨z.val,hΔ z.property⟩=see g S T G z.val) →
    f∈«Y» ∧ ∀ z : ↥Γ,mesh I site s*f z=see g S T G z.val

theorem route {R₁ : ℕ} (h : Data Γ g S T I site value F δ e N μ)
    (hh : Current Γ g S T I site value D B L n s R gain cost)
    (hr : N*D≤R) {«X» J : Space Γ k} [Module.Finite k «X»] [Module.Finite k J]
    (hx : Represents g S T I site value N R D B L 0 «X»)
    (hj : Represents g S T I site value N R₁ (D+p) B L n J) :
    ∃ Δ : Finset ι, ∃ hΔ : Δ⊆Γ, Δ.card≤cost ∧ ∃ E : Space Γ k,
      Module.Finite k E ∧ gain+finrank k ↥(«X» ⊓ J) ≤ finrank k E ∧
        Test Γ g S T I site value D B L n s R («X» ⊓ J) E Δ hΔ := by
  obtain ⟨Δ,hΔ,hc,E,hE,hg,hf,hsep⟩ := hh
  let «Y» := «X» ⊓ J
  have hs (f) (he : f∈E) (q) (hq : q∈«Y») (G : Poly k) (hG : limited D B L G)
      (hv : ∀ z : ↥Δ, mesh I site s*(f+q) ⟨z.val,hΔ z.property⟩=see g S T G z.val) :
      f=0 ∧ ∀ z:↥Γ,mesh I site s*(f+q) z=see g S T G z.val := by
    obtain ⟨P,hP,hq'⟩ := (hx q).mp hq.1
    have hp := hP.shift s le_rfl hr
    obtain ⟨hz,ha⟩ := hsep hΔ _ he (G-C (mesh I site s)*P) (slim_sub hG hp.1) (by
      intro z
      have ha:=hv z
      rw [Pi.add_apply,hq',mul_add] at ha
      rw [←eq_sub_iff_add_eq] at ha
      simpa only [see,map_sub,map_mul,eval_C] using ha)
    refine ⟨hz,fun z => ?_⟩
    have hb := ha _ z.property
    rw [hz,zero_add,hq']
    symm
    simpa only [see,map_sub,map_mul,eval_C,sub_eq_zero] using hb
  have hdis : E ⊓ «Y»=⊥ := by
    apply eq_bot_iff.mpr
    intro f ha
    have hz := hs _ ha.1 (-f) («Y».neg_mem ha.2) 0 (by simp [limited]) (by simp [see])
    exact (Submodule.mem_bot k).mpr hz.1
  letI : Module.Finite k E := hE
  refine ⟨Δ,hΔ,hc,E ⊔ «Y»,inferInstance,?_,?_,?_⟩
  · have hm := Submodule.finrank_sup_add_finrank_inf_eq E «Y»
    rw [hdis,finrank_bot,add_zero] at hm
    rw [hm]
    exact Nat.add_le_add_right hg _
  · intro w hw z
    obtain ⟨f,he,q,hq,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨P,hP,hq'⟩ := (hx q).mp hq.1
    obtain ⟨Q,hQ,hq''⟩ := (hj q).mp hq.2
    rw [Pi.add_apply]
    refine ⟨(Polynomial.natDegree_add_le ..).trans (max_le (hf _ he z).1 ?_),?_⟩
    · rw [hq']
      exact hP.read_le hr _ _ _ (h.height _ z.property)
    intro i hi ht
    apply dvd_add ((hf _ he z).2 _ hi ht)
    rw [hq'']
    exact tube_eval (S z.val) (T z.val) ht (hQ.2.2 i hi)
  intro w hw G hG ha
  obtain ⟨f,he,q,hq,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨hz,hc'⟩ := hs f he q hq G hG ha
  exact ⟨by rwa [hz,zero_add],hc'⟩

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem tune {R₁ : ℕ} (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F (D+p) B L)
    (hr : N*D+altitude N F+I.card*n≤R) (hrp : N*(D+p)≤R₁)
    {P Q G : Poly k}
    (hP : Fits I site value N R D B L 0 P)
    (hQ : Fits I site value N R₁ (D+p) B L n Q)
    (hG : Fits I site value N r D B L (n+s) G)
    (ep : ∀ z∈Γ,see g S T Q z=see g S T P z)
    (eg : ∀ z∈Γ,see g S T G z=mesh I site s * see g S T P z) :
    ∃ W, Fits I site value N R D B L n W ∧
        ∀ z∈Γ,see g S T W z=see g S T P z := by
  have hM := hP.shift s (le_refl _) (by omega)
  have hu := slim_sub hQ.1 (slim_up hP.1 p)
  have hv := slim_sub hG.1 hM.1
  obtain ⟨U,he⟩ := hc _ hu (by
    intro z hz
    have hh := ep _ hz
    unfold see at *
    rw [map_sub,hh,sub_self])
  obtain ⟨V,hf⟩ := hc.down _ hv (by
    intro z hz
    have hh := eg _ hz
    unfold see at *
    simp [hh])
  rw [he] at hu
  rw [hf] at hv
  have hU := sieve_divide h.ne h.weight h.velocity h.fst h.snd hu
  have hV := sieve_divide h.ne h.weight h.velocity h.fst h.snd hv
  have hd : N*(D-δ)+I.card*n ≤ R-altitude N F := by
    have := Nat.mul_le_mul_left N (Nat.sub_le D δ)
    omega
  obtain ⟨W,hW,hw,h₁⟩ := paste (site:=site) (value:=value) (P:=U)
    (B:=B-e) (L:=L-1) (q:=fun i => n-μ i) h.inj hd (fun i hi => Nat.sub_le ..) (by
      intro i hi
      by_cases hh : n≤μ i
      · refine ⟨0,by intro u hu;simp at hu,?_⟩
        simp [Nat.sub_eq_zero_of_le hh]
      apply crop (Nat.sub_le_sub_right (Nat.le_add_right D p) δ) hU hV
        (mesh_exact h.inj hi s)
      have hvv : C (px-pc (site i))^(n+s) ∣
          tube (site i) (value i) (F*(C (mesh I site s)*U-V)) := by
        rw [show F*(C (mesh I site s)*U-V) = C (mesh I site s)*Q-G by
          linear_combination -C (mesh I site s)*he+hf]
        rw [map_sub (tube _ _)]
        have hs := (hQ.shift s le_rfl hrp).2.2 i hi
        exact dvd_sub hs (hG.2.2 i hi)
      have hx := divide_tube _ _ _ _ (h.upper i hi) hvv
      rwa [show n-μ i+s=n+s-μ i by omega])
  have hm := slim_mul h.size hW w
  have ht : altitude N (F*W) ≤ R := (altitude_product (le_refl _) hw).trans (by omega)
  refine ⟨P+F*W,⟨?_,?_,?_⟩,?_⟩
  · intro u hh
    exact (Finset.mem_union.mp (support_add hh)).elim (hP.1 u) (hm u)
  · have hn : limited D B L (-(F*W)) := fun u hu => hm u (by simpa using hu)
    have ha : altitude N (-(F*W))≤R := by simpa [altitude] using ht
    simpa using short_sub hP.1 hn hP.2.1 ha (by omega)
  · intro i hi
    rw [show P+F*W=Q-F*(U-W) by linear_combination -he,map_sub (tube _ _),map_mul (tube _ _)]
    exact dvd_sub (hQ.2.2 i hi) ((pow_dvd_pow _ (show n≤μ i+(n-μ i) by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul (h.lower i hi) (h₁ i hi)))
  · intro z hz
    have hh := h.zero z hz
    unfold see at *
    simp [hh]


end
section
variable {gain cost t : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem link (h : Data Γ g S T I site value F δ e N μ) (w : Room δ e D B L)
    (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    {U V W «X» «Y» «Z» J : Space Γ k}
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    [Module.Finite k «X»] [Module.Finite k «Y»] [Module.Finite k «Z»]
    [Module.Finite k J]
    (hr : N*D+altitude N F+I.card*n≤R) {R₁ : ℕ} (hr₁ : R≤R₁) (hr₂ : N*(D+p)≤R₁)
    (hv₀ : N*(D+p)≤r) {a : Polynomial k} (ha : ∀ i∈I,a.eval (site i)=value i)
    (hq : R+s*I.card+altitude N (pivot a^p)≤t)
    (hq' : r+s*I.card≤t)
    (hu : Represents g S T I site value N (R+s*I.card) D B L (n+s) U)
    (hv : Represents g S T I site value N r (D+p) B L (n+p) V)
    (hw : Represents g S T I site value N t (D+p) B L (n+s+p) W)
    (hx : Represents g S T I site value N R D B L 0 «X»)
    (hy : Represents g S T I site value N R D B L n «Y»)
    (hz : Represents g S T I site value N R₁ (D+p) B L 0 «Z»)
    (hj : Represents g S T I site value N R₁ (D+p) B L n J)
    (hc' : Current Γ g S T I site value D B L n s R gain cost) :
    finrank k U + finrank k V + gain + finrank k J + finrank k «X» ≤
      finrank k W + cost*(R+s*I.card+1-(s*I.card+n*A)) +
        finrank k «Y» + finrank k «Z» := by
  have hD : N*D≤N*(D+p) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  obtain ⟨Δ,hΔ,hd,E,hE,hgain,hh⟩ := route h hc' (by omega) hx hj
  letI : Module.Finite k E := hE
  have h₀ : «X» ⊔ J ≤ «Z» := by
    apply sup_le
    · intro f hf
      obtain ⟨P,hP,hf⟩ := (hx f).mp hf
      exact (hz f).mpr ⟨P,⟨slim_up hP.1 _,hP.2.1.trans hr₁,hP.2.2⟩,hf⟩
    · intro f hf
      obtain ⟨P,hP,hf⟩ := (hj f).mp hf
      exact (hz f).mpr ⟨P,⟨hP.1,hP.2.1,fun i hi => by simp⟩,hf⟩
  have h₁ := Submodule.finrank_mono h₀
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq «X» J
  have h₃ := Nat.mul_le_mul_right (R+s*I.card+1-(s*I.card+n*A)) hd
  suffices h₄ : finrank k U + finrank k V + finrank k E ≤ finrank k W +
      Δ.card*(R+s*I.card+1-(s*I.card+n*A)) + finrank k «Y» by omega
  refine joint hΔ (fun z => (g z-a)^p) (fun _ => mesh I site s) ?_ ?_
    (fun _ _ => mesh_ne I site s) ?_ ?_ ?_
  · intro u hU
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    refine (hw _).mpr ⟨G*pivot a^p,hG.raise p ha hq,?_⟩
    intro z
    rw [hu]
    simp [see,pivot,mul_comm]
  · intro v hV
    obtain ⟨G,hG,hv⟩ := (hv _).mp hV
    have ht := hG.shift s hq' hv₀
    rw [add_right_comm] at ht
    refine (hw _).mpr ⟨C (mesh I site s)*G,ht,?_⟩
    intro z
    rw [hv]
    simp [see]
  · intro u hU f hF he z
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    have h₀ := (hh.clear f hF G hG.1 (fun y => (he y).symm.trans (hu _))).2 z
    exact (hu _).trans h₀.symm
  · intro u hU v hV he f hF z hn
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    exact River.band h (by omega) hG hit a ha z (hu z) (hh.size f hF z).1
      ⟨v z,he z⟩ (hh.size f hF z).2 hn
  intro u hU v hV f hF he₃ _
  obtain ⟨G,hG,hu⟩ := (hu _).mp hU
  have hG' (z : ↥Γ) := (he₃ z).symm.trans (hu z)
  have hm := (hh.clear f hF G hG.1 (fun z => hG' _)).1
  obtain ⟨P,hP,hf⟩ := (hx _).mp hm.1
  obtain ⟨Q',hQ',hj'⟩ := (hj f).mp hm.2
  obtain ⟨P',hP',hp⟩ := tune h w hc hr hr₂ hP hQ' hG
    (fun z hz => (hj' ⟨z,hz⟩).symm.trans (hf ⟨z,hz⟩))
    (fun z hz => (hG' ⟨z,hz⟩).symm.trans (congrArg _ (hf ⟨z,hz⟩)))
  exact (hy f).mpr ⟨P',hP',fun z => (hf z).trans (hp z.val z.property).symm⟩


end
end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

private theorem river_numbers {loss x y z g f R r m b p₀ a c d e t i j h u s gain α β γ χ «Y» J «X» «Z» : ℕ}
    (hr : m+b≤R)
    (hx : x+a+i=g*(R+1)+c+d+j)
    (hy : y+t+e=f*(r+1)+u+h)
    (hz : z+t+s=f*(r+m+1)+u+p₀)
    (hh : «X»+γ=«Y»+α)
    (hl : «Z»+β=J+χ)
    (ht : x+y+gain+J+«X» ≤ z+g*(R+1-(m+b))+«Y»+«Z»+loss) :
    c+d+(m+b)*g+s+(j+h)+gain+α+β ≤ a+i+m*f+e+p₀+χ+γ+loss := by
  have h₀ := congrArg (fun k => g*k) (show R+1-(m+b)+(m+b)=R+1 by omega)
  have h₁ : f*(r+m+1)=f*(r+1)+m*f := by ring
  rw [mul_add,mul_comm g (m+b)] at h₀
  omega

private theorem toll_free (D B L : ℕ) : toll D B L 0 = 0 := by
  simp [toll,price,sq,tri]

theorem Data.river (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (n k₀ : ℕ) {gain cost loss : ℕ}
    (ha : A≤I.card)
    (extra : River.Current Γ g S T I site value D B L n k₀
      (N*D+altitude N F+I.card*n) gain cost)
    (hloss : (cost-gap δ e D B L)*(N*D+altitude N F+I.card*n+1-n*A)≤loss) :
    altitude N F*cells (D-δ) (B-e) (L-1) + N*degrees (D-δ) (B-e) (L-1) +
    (k₀*I.card+n*A)*gap δ e D B L +
    I.card*toll (D+p) B L (n+k₀+p) +
    (∑ i∈I,(toll (D-δ) (B-e) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-e) (L-1) (n+p-μ i))) +
    gain + I.card*toll D B L n +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n-μ i)) ≤
    N*degrees D B L + I.card*toll D B L (n+k₀) +
    k₀*I.card*gap δ e (D+p) B L +
    I.card*toll (D+p) B L (n+p) +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n+k₀+p-μ i)) +
    I.card*toll (D+p) B L n +
    (∑ i∈I,toll (D-δ) (B-e) (L-1) (n-μ i)) + loss := by
  let f := Lagrange.interpolate I site value
  have hf : ∀ i∈I, f.eval (site i)=value i := fun i hi =>
    Lagrange.eval_interpolate_at_node value h.inj hi
  let R := N*D+altitude N F+I.card*n
  let r := R+k₀*I.card+altitude N (pivot f^p)+N*(D+p)+altitude N F+I.card*(n+p)
  have hD := Nat.mul_le_mul_left N (Nat.le_add_right D p)
  have hr : N*D+altitude N F+I.card*(n+k₀) ≤ R+k₀*I.card := by
    rw [Nat.mul_add I.card n k₀,mul_comm I.card k₀]
    unfold R
    omega
  have ht : N*(D+p)+altitude N F+I.card*(n+p) ≤ r := by unfold r;omega
  have hu : N*(D+p)+altitude N F+I.card*(n+k₀+p) ≤ r+k₀*I.card := by
    rw [add_right_comm n k₀,Nat.mul_add I.card (n+p),mul_comm k₀]
    omega
  have hR : N*D+altitude N F+I.card*n≤R := by unfold R;omega
  have hR' : N*(D+p)+altitude N F+I.card*n≤r := by unfold r;rw [Nat.mul_add I.card n p];omega
  obtain ⟨U,hU,u,du⟩ := h.compute w hc.down _ _ hr
  obtain ⟨V,hV,v,dv⟩ := h.compute (w.up p) hc _ _ ht
  obtain ⟨W,hW,z,dw⟩ := h.compute (w.up p) hc _ _ hu
  obtain ⟨«X»,hX,x,dx⟩ := h.compute w hc.down 0 R (by rw [mul_zero];omega)
  obtain ⟨«Y»,hY,y,dy⟩ := h.compute w hc.down n R (by omega)
  obtain ⟨«Z»,hZ,c,dz⟩ := h.compute (w.up p) hc 0 r (by rw [mul_zero];omega)
  obtain ⟨J,hJ,j,dj⟩ := h.compute (w.up p) hc n r hR'
  letI : Module.Finite k U := hU
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  letI : Module.Finite k «X» := hX
  letI : Module.Finite k «Y» := hY
  letI : Module.Finite k «Z» := hZ
  letI : Module.Finite k J := hJ
  have gg := River.link h w hc hit hR (by unfold r;omega : R≤r) (by omega) (by omega : N*(D+p)≤r) hf
    (by unfold r;omega : R+k₀*I.card+altitude N (pivot f^p)≤r+k₀*I.card) le_rfl
    u v z x y c j extra
  rw [Finset.sum_add_distrib]
  rw [add_assoc (gap _ _ _ _ _ * _) _ (N * degrees _ _ _)] at dv dw
  simp only [Nat.zero_sub,toll_free,mul_zero,add_zero,Finset.sum_const_zero] at dx dz
  have hl : finrank k «X»+(∑ i∈I,toll (D-δ) (B-e) (L-1) (n-μ i)) =
      finrank k «Y»+I.card*toll D B L n := by omega
  have hh : finrank k «Z»+(∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n-μ i)) =
      finrank k J+I.card*toll (D+p) B L n := by omega
  have hNA : n*A≤I.card*n := by rw [mul_comm I.card]; exact Nat.mul_le_mul_left n ha
  have sk : R+k₀*I.card+1-(k₀*I.card+n*A)=R+1-n*A := by omega
  have hp := Nat.mul_le_mul_right (R+1-n*A)
    (show cost≤gap δ e D B L+(cost-gap δ e D B L) by omega)
  rw [add_mul] at hp
  change (cost-gap δ e D B L)*(R+1-n*A)≤loss at hloss
  apply river_numbers (loss:=loss) (by unfold R;omega : k₀*I.card+n*A≤R+k₀*I.card) du dv dw hl hh
  rw [sk] at gg ⊢
  omega

end Sieve
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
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
private theorem fee7 (u:ℕ) (hu:u≤8) :
    toll 276 68 10509 (447-u) + toll 83 68 10509 (61-u) ≤
      (toll 83 68 10509 (254-u) + toll 276 68 10509 (254-u)) + toll 276 68 10509 (61-u) + 21161716259 * Tensor.ridge 18 u + 274077328509756 := by
  interval_cases u <;> decide +kernel

theorem end7 (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    (hs : Supply P Q (mesh I site 193 * mesh I site 61) 6 10510 132162 m)
    (hc : (∑ i∈I,Tensor.ridge 18 (μ i)) + 16652412 ≤
      3964860 + 18*altitude 132162 (law P Q) + 3*m) : False := by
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
  have hx:=hs.current (D:=90) (B:=69) (j:=10)
    (R:=132162*90+altitude 132162 (law P Q)+I.card*61)
    ht ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=193) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 61 193 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => fee7 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*381087345000 + 2746585822288668000 +
    (193*I.card+10876605)*55865488555 + I.card*557772225452575 +
    (∑ i∈I, (toll 83 68 10509 (254-μ i) + toll 276 68 10509 (254-μ i))) + 580*(m*110481121) + I.card*7917077130860 + (∑ i∈I, toll 276 68 10509 (61-μ i)) ≤
    3386212045423439820 + I.card*85364342951860 + 193*I.card*77468281565 +
    I.card*194436277253505 + (∑ i∈I, toll 276 68 10509 (447-μ i)) + I.card*8528037729990 + (∑ i∈I, toll 83 68 10509 (61-μ i)) +
    176452335 * (11894580+altitude 132162 (law P Q)+I.card*61+1-10876605) at hx'
  have := h.size
  omega

end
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
section
def detects {R : Type} [CommRing R] (Γ Δ : Finset ι) (W : Submodule R (ι→R)) : Prop :=
  ∀ P ∈ W, (∀ z∈Δ,P z=0) → ∀ z∈Γ,P z=0

theorem enlarge {R J M : Type} [CommRing R] [IsDomain R] [Fintype J] [Fintype M]
    (W : Submodule R (ι→R)) (hd : detects Γ Δ W) (hΔ : Δ⊆Γ)
    (e : (M→R) →ₗ[R] (ι→R)) (K : (J→R) →ₗ[R] (M→R))
    (hm : Function.Injective K) (hk : ∀ f,e (K f)∈W) :
    ∃ Θ⊆Γ, Θ.card + Fintype.card J ≤ Δ.card+Fintype.card M ∧
      detects Γ Θ (W ⊔ LinearMap.range e) := by
  classical
  let ok (s : Finset ι) := detects Γ (Δ∪s) (W ⊔ LinearMap.range e)
  let U := Γ.powerset.filter ok
  have hw : Γ∈U := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun x _ hx z hz => hx _ (mem_union_right _ hz)⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image U Finset.card ⟨_,hw⟩
  obtain ⟨hd',ha⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp hd'
  refine ⟨Δ∪A,union_subset hΔ hs,?_,ha⟩
  have sep (i : A) : ∃ x : M→R, ∃ y∈W, (y+e x) i ≠ 0 ∧
      (∀ j∈Δ, (y+e x) j=0) ∧ ∀ j:A,j≠i → (y+e x) j=0 := by
    have he : ¬ok (A.erase i) := by
      intro h
      exact (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), h⟩))
    unfold ok detects at he
    push Not at he
    obtain ⟨p,hp,hx,z,hz,hn⟩ := he
    obtain ⟨y,hy,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
    refine ⟨x,y,hy,?_,fun _ h => hx _ (mem_union_left _ h),
      fun j hj => hx _ (mem_union_right _ (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩))⟩
    intro hi
    refine hn (ha _ (Submodule.mem_sup.mpr ⟨y,hy,_,⟨x,rfl⟩,rfl⟩) ?_ z hz)
    intro b hb
    by_cases h : b = i
    · exact h.symm ▸ hi
    exact hx b (by simpa [h] using hb)
  choose x y hy hx hp he using sep
  let B := Pi.basisFun R J
  let v : (↥A ⊕ J) → M → R := Sum.elim x (fun j => K (B j))
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro d h
    rw [Fintype.sum_sum_type] at h
    change (∑ i : A, d (.inl i) • x i) + (∑ j : J, d (.inr j) • K (B j)) = 0 at h
    have h₀ : (∑ i : A,d (.inl i) • (y i + e (x i)))∈W := by
      simp only [smul_add,sum_add_distrib,←map_smul,←map_sum]
      rw [eq_neg_of_add_eq_zero_left h,map_neg]
      simp only [←map_smul,←map_sum]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (hy i)) (W.neg_mem (hk _))
    have hl (i : A) : d (.inl i) = 0 := by
      have ho := hd _ h₀ (by
        intro z hz
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero (fun b _ => by rw [Pi.smul_apply,hp b z hz,smul_zero])) _ (hs i.property)
      rw [Finset.sum_apply,Fintype.sum_eq_single i] at ho
      · exact (mul_eq_zero.mp (show d (.inl i) * (y i+e (x i)) i = 0 from ho)).resolve_right (hx i)
      intro j hj
      rw [Pi.smul_apply,he j i (Ne.symm hj),smul_zero]
    simp only [hl,zero_smul,sum_const_zero,zero_add,←map_smul,←map_sum] at h
    have hz : (∑ j:J,d (.inr j) • B j)=0 := hm (h.trans (map_zero K).symm)
    have hr := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => d (.inr j)) hz
    exact Sum.rec hl hr
  have hh := hli.fintype_card_le_finrank
  simp only [Fintype.card_sum,Fintype.card_coe,Module.finrank_pi] at hh
  have := card_union_le Δ A
  omega

end
section
private theorem coeff_formula (G:Poly k) (i:ℕ) :
    (velocity k G).coeff i = ∑ u∈G.support,
      if i=u 1 then base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3)) else 0 := by
  conv_lhs => rw [G.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have he : velocity k (C (G.coeff u) * («X» 0 ^ u 0 * «X» 1 ^ u 1 * «X» 2 ^ u 2 * «X» 3 ^ u 3)) =
      pc (base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3))) * px^(u 1) := by
    simp only [map_mul,map_pow,velocity_C,velocity_X]
    simp
    <;> ring
  rw [he,Polynomial.coeff_C_mul_X_pow]

private theorem visible {G:Poly k} {i:ℕ} (hn : (velocity k G).coeff i≠0) :
    ∃ u∈G.support, i=u 1 ∧ degreeOf 1 ((velocity k G).coeff i) ≤ u 0 := by
  have hG : ((G.support).filter (fun u => i=u 1)).Nonempty := by
    by_contra h
    apply hn
    rw [coeff_formula]
    refine sum_eq_zero (fun u hu => if_neg (fun he => h ⟨u,mem_filter.mpr ⟨hu,he⟩⟩))
  obtain ⟨u,hu,hm⟩ := exists_max_image _ (fun u => u 0) hG
  refine ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
  rw [coeff_formula]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun v hv => ?_)
  split
  · rename_i h
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (base_degree _ _ Dp).le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_)
    simpa [degreeOf_X] using hm v (mem_filter.mpr ⟨hv,h⟩)
  simp


structure Pure (Q β H : Four k) (N a : ℕ) : Prop where
  fact : Q = β * H
  zero : degreeOf 1 β = 0
  narrow : narrow β
  short : degreeOf 0 β ≤ N
  left : degreeOf 2 H = 0
  right : degreeOf 3 H = 0
  deg : degreeOf 1 H = a

variable {β H : Four k}

theorem pure_split (h : Pure Q β H N a) (hc : IsRelPrime P Q) (hQ : Q≠0)
    {E F : Poly k} (hl : ∀ u∈F.support,u 0<a)
    (he : embed k H * E + embed k P * F = 0) : E = 0 ∧ F = 0 := by
  have nh : H ≠ 0 := by
    intro hz
    apply hQ
    rw [h.fact,hz,mul_zero]
  have cop : IsRelPrime P H := hc.of_dvd_right (by rw [h.fact];exact dvd_mul_left _ _)
  have hz := congrArg (velocity k) he
  simp only [map_add,map_mul,map_zero,←from_C,RingEquiv.apply_symm_apply] at hz
  have hf : velocity k F = 0 := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    by_contra hne
    have h₁ := congrArg (fun w : Polynomial (Four k) => w.coeff i) hz
    simp only [Polynomial.coeff_add,Polynomial.coeff_zero,Polynomial.coeff_C_mul] at h₁
    have hd : H ∣ P * (velocity k F).coeff i := by
      rw [eq_neg_of_add_eq_zero_right h₁]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    have hv : H ∣ (velocity k F).coeff i := cop.symm.dvd_of_dvd_mul_left hd
    obtain ⟨u,hu,_,hh⟩ := visible hne
    obtain ⟨W,hw⟩ := hv
    have nw : W ≠ 0 := by
      rintro rfl
      rw [hw,mul_zero] at hne
      contradiction
    rw [hw,degreeOf_mul_eq nh nw,h.deg] at hh
    have := hl _ hu
    omega
  have hf' := (velocity k).injective (hf.trans (map_zero _).symm)
  have hh : embed k H ≠ 0 := by rw [←from_C];simp [nh]
  rw [hf',mul_zero,add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left hh,hf'⟩

abbrev Stripe (a B L : ℕ) := Fin a × Fin (B+1) × Fin L × Fin L

def ridge (c : Stripe a B L) : Fin 4 →₀ ℕ := idx c.1.val c.2.1.val c.2.2.1.val c.2.2.2.val

def sheet (f : Stripe a B L → Polynomial k) :=
  ∑ c, C (f c) * monomial (ridge c) (1:Polynomial k)

theorem sheet_coeff (f : Stripe a B L → Polynomial k) (c : Stripe a B L) :
    (sheet f).coeff (ridge c) = f c := by
  apply idx_coeff
  rintro ⟨i,j,m,n⟩ ⟨v,w,q,r⟩ h
  have ht i := DFunLike.congr_fun h i
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  simp [ridge,idx,Finsupp.single_apply] at h0 h1 h2 h3
  simp [Fin.ext h0,Fin.ext h1,Fin.ext h2,Fin.ext h3]

theorem sheet_support (f : Stripe a B L → Polynomial k) {u : Fin 4 →₀ ℕ}
    (hu : u∈(sheet f).support) : u 0<a ∧ u 1≤B ∧ u 2<L ∧ u 3<L := by
  by_contra h
  apply mem_support_iff.mp hu
  rw [sheet,coeff_sum]
  apply sum_eq_zero
  intro c _
  have he : u ≠ ridge c := by
    rintro rfl
    apply h
    simp [ridge,idx,Finsupp.single_apply]
    omega
  simp [coeff_C_mul,coeff_monomial,he,Ne.symm he]

end
end
end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
section
variable {K : Type} [Field K] {U V P : K[X][X]} {a b : K}
  {i d e u r q w z v H N : ℕ} {g : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem twin_fee (hu : U.natDegree=2) (hv : V.natDegree=r)
    (hf : fiber U≠0) (hs : u≤r+6)
    (ho : Koala29.Contact.Syl.ordinary (U^2*V) (u-1)) (hk : vertical_order (U^2*V) u) :
    «X»^(u-(r+2)) ∣ polarDisc 2 U * (V.coeff r)^2 := by
  obtain ⟨w,hw,hw'⟩ := pick_exact hf
  have hx := twin_disc hu hv hf hw (hw'.trans hu.le) hs ho hk
  let s := max (floorShare r (floorOrd u w) (floorVert u 2 w)) (if «X»∣V.coeff r then 1 else 0)
  have hm : «X»^s ∣ V.coeff r := by
    have hl := floor_orders hu hf hw ho hk
    have hf := floor_share hv hl.1 hl.2
    rw [C_dvd_iff_dvd_coeff] at hf
    have hh := hf r
    by_cases h : «X»∣V.coeff r
    · unfold s
      rw [if_pos h]
      rcases le_total 1 (floorShare r (floorOrd u w) (floorVert u 2 w)) with hv|hv
      · rwa [max_eq_left hv]
      rwa [max_eq_right hv,pow_one]
    unfold s
    rwa [if_neg h,max_eq_left (Nat.zero_le _)]
  have hd := mul_dvd_mul hx (pow_dvd_pow_of_dvd hm 2)
  rw [←pow_mul,←pow_add] at hd
  refine (pow_dvd_pow _ ?_).trans hd
  change u-(r+2)≤u-(r+2)-2*s+s*2
  omega

theorem twin_budget (hu : U.natDegree=2) (hv : V.natDegree=r)
    (he : ((1+1:ℕ):K)≠0)
    (hfree : IsRelPrime U U.derivative) (hn : V≠0)
    (hU : weighted U N (2*N+z)) (hV : weighted V N (r*N+v))
    (hh : (r+5)*N+2*z+v≤H)
    (hi : Set.InjOn site ↑I)
    (hc : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) (U^2*V)) (μ i-1) ∧
       vertical_order (moved (site i) (value i) (U^2*V)) (μ i))
    (hμ : ∀i∈I,μ i≤r+6) :
    (∑ i∈I,(μ i-(r+2)))+2*((r+5)*N)≤2*N+2*H := by
  obtain ⟨hf,hd,_⟩ := simple_axis Dp hu he hfree
  have h₁ := leadingCoeff_ne_zero.mpr hn
  have h₂ := hV V.natDegree (by rwa [coeff_natDegree])
  rw [coeff_natDegree,hv] at h₂
  have h₃ : (polarDisc 2 U).natDegree≤1*(2*N+2*z) := polarDisc_height (e:=1) hU
  have h₄ : (∑ i∈I,(μ i-(r+2))) ≤ (polarDisc 2 U * V.leadingCoeff^2).natDegree := by
    refine charge_length (mul_ne_zero hd (pow_ne_zero 2 h₁)) hi ?_
    intro i h
    rw [←xd_taylor,taylor_mul,taylor_pow,←polarDisc_moved (site i) (value i) hu he,
      ←top_shift hv (site i) (value i)]
    have hx := hc i h
    simp only [_root_.map_mul,_root_.map_pow] at hx
    exact twin_fee (by rw [moved_natDegree,hu]) (by rw [moved_natDegree,hv])
      (moved_full _ _ hf) (hμ i h) hx.1 hx.2
  rw [natDegree_mul hd (pow_ne_zero 2 h₁),natDegree_pow] at h₄
  omega

end
section
variable {K : Type} [Field K] {U V P Q : K[X][X]} {a b : K}
  {i d e u r q w z v H N : ℕ} {g : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem irreducible_separated (hp : P.natDegree≠0) (hi : Irreducible P)
    (he : (P.natDegree:K)≠0) :
    P.IsPrimitive ∧ IsRelPrime P P.derivative := by
  obtain ⟨e,h⟩ := Nat.exists_eq_succ_of_ne_zero hp
  change P.natDegree=e+1 at h
  rw [h] at he
  constructor
  · intro u hut
    obtain ⟨T,hT⟩ := hut
    rcases hi.isUnit_or_isUnit hT with h₁|h₁
    · exact isUnit_C.mp h₁
    have hx := natDegree_mul_le (p:=C u) (q:=T)
    rw [←hT,natDegree_C,natDegree_eq_zero_of_isUnit h₁] at hx
    omega
  apply hi.isRelPrime_iff_not_dvd.mpr
  have hn : derivative P ≠ 0 := by
    intro hz
    have hc' : (derivative P).coeff e ≠ 0 := by
      rw [coeff_derivative,← Nat.cast_succ,← h,coeff_natDegree]
      apply mul_ne_zero
      · exact leadingCoeff_ne_zero.mpr hi.ne_zero
      rw [← map_natCast (C : K →+* K[X])]
      exact C_ne_zero.mpr he
    simp [hz] at hc'
  intro hd
  have hu := natDegree_le_of_dvd hd hn
  rw [diff_degree h he] at hu
  omega

theorem double_divisor (hn : Q≠0) (hs : P∣Q) (hprim : P.IsPrimitive)
    (hc : ∀j:ℕ, 0<j → j≤Q.natDegree → (j:K)≠0)
    (hh : ¬IsRelPrime P P.derivative) :
    ∃ U : K[X][X], 0<U.natDegree ∧ U.IsPrimitive ∧ IsRelPrime U U.derivative ∧ U^2∣Q := by
  by_contra hm
  apply hh
  intro W hW hP
  by_contra hne
  obtain ⟨T,hT,hTW⟩ := WfDvdMonoid.exists_irreducible_factor hne
    (ne_zero_of_dvd_ne_zero hn (hW.trans hs))
  have hTP := hTW.trans hW
  have he : 0<T.natDegree := by
    by_contra! h
    have hx := eq_C_of_natDegree_eq_zero (show T.natDegree=0 by omega)
    rw [hx] at hTP
    exact hT.not_isUnit (hx.symm ▸ isUnit_C.mpr (hprim _ hTP))
  obtain ⟨ht,hf⟩ := irreducible_separated (by omega : T.natDegree≠0) hT
    (hc _ he (natDegree_le_of_dvd (hTP.trans hs) hn))
  have hD := hTW.trans hP
  obtain ⟨V,hV⟩ := hTP
  rw [hV,derivative_mul] at hD
  have h₁ := (dvd_add_left (dvd_mul_right T (derivative V))).mp hD
  have h₂ := hf.dvd_of_dvd_mul_left h₁
  apply hm
  refine ⟨T,he,ht,hf,?_⟩
  exact dvd_trans (by rw [pow_two,hV];exact mul_dvd_mul_left _ h₂ : T^2∣P) hs

def double_bill (I : Finset ι) (μ : ι→ℕ) (d H N : ℕ) : Prop :=
  (∑ i∈I,spring d (μ i)) + 2*d*(d*N) ≤ 2*d*N+3*(N+83839)+2*d*H ∨
  (∑ i∈I,(μ i-(d-3)))+2*(d*N)≤2*N+2*H

theorem double_cost (hd : 5≤d) (hd' : d≤6) (ha : P.natDegree≤d) (hb : Q.natDegree+1=d)
    (hp : IsRelPrime P Q) (hw : weighted P N H) (hw' : weighted Q N (H-N))
    (hh : d*N≤H) (hcast : ∀j:ℕ, 0<j → j≤d → (j:K)≠0)
    (hu : 0<U.natDegree) (hprim : U.IsPrimitive)
    (hfree : IsRelPrime U U.derivative) (hsq : U^2∣Q)
    (hi : Set.InjOn site ↑I)
    (hc : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) (μ i-1) ∧
       Koala29.Contact.Syl.ordinary (moved (site i) (value i) Q) (μ i-1) ∧
       (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) P -
         «X»*moved (site i) (value i) Q) (μ i-1+2)))
    (hμ : ∀i∈I,μ i≤d+1) (hs : samples I site value N) (hsize : I.card≤262144) :
    double_bill I μ d H N := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  have hrel := hp.symm.of_dvd_left ((dvd_pow_self _ (by decide : 2≠0)).trans hsq)
  obtain ⟨V,rfl⟩ := hsq
  have hn₁ := left_ne_zero_of_mul hn
  have hn₂ := right_ne_zero_of_mul hn
  rw [natDegree_mul hn₁ hn₂,natDegree_pow] at hb
  obtain ⟨z,v,hU,hV,hz⟩ := crest_split (ne_zero_of_natDegree_gt hu) hn₂ hw'
  have hN := Nat.mul_le_mul_right N (by omega : 1≤d)
  rw [one_mul] at hN
  have h₁ : d*N+2*z+v≤H := by
    rw [←hb,Nat.succ_mul] at hh ⊢
    omega
  by_cases he : U.natDegree=1
  · left
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show V.natDegree≠0 by omega)
    have he' : d=r+4 := by omega
    rw [hr] at hV
    rw [he] at hU
    rw [he'] at ha hμ h₁ ⊢
    exact spring_budget (by omega) (by omega) he hr (hcast _ (by omega) (by omega))
      hprim hU hV hw ha h₁ hrel hi hc hμ hs hsize
  right
  have he' : U.natDegree=2 := by omega
  rw [he'] at hU
  have he'' : d=V.natDegree+5 := by omega
  rw [he''] at h₁ hμ ⊢
  rw [show V.natDegree+5-3=V.natDegree+2 by omega]
  exact twin_budget he' rfl (hcast _ (by omega) (by omega)) hfree hn₂ hU hV h₁ hi
    (value:=value) (fun i h => ⟨(hc i h).2.1,vertical_contact (hc i h).2.2⟩) hμ

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem flint_fee51 (u:ℕ) (hu:u≤6) :
    toll 1299 244 14399 (1647-u) + toll 677 244 14399 (403-u) ≤
      (toll 677 244 14399 (1025-u) + toll 1299 244 14399 (1025-u)) + toll 1299 244 14399 (403-u) + 2824657920000*Tensor.spring 5 (u) + 17032504366080000 := by
  interval_cases u <;> decide +kernel

private theorem Data.flint51 (h : Data Γ g S T I site value F 5 1 132162 μ)
    (hc : Cuts Γ g S T F 1304 245 14400)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤6)
    (hh : 660810≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.spring 5 (μ i))+6608100 ≤ 1969623+10*altitude 132162 F) : False := by
  have w : Room 5 1 682 245 14400 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=622) w hc hit 403 622 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => flint_fee51 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*28246579200000 + 1474590852343526400000 +
    (622*I.card+71856915)*348810848283 + I.card*56460249934211485 +
    (∑ i∈I, (toll 677 244 14399 (1025-μ i) + toll 1299 244 14399 (1025-μ i))) + 0 + I.card*2651504395101986 + (∑ i∈I, toll 1299 244 14399 (403-μ i)) ≤
    1503191659847378772396 + I.card*17936418018816517 + 622*I.card*482195666895 +
    I.card*21443311418692670 + (∑ i∈I, toll 1299 244 14399 (1647-μ i)) + I.card*2651504395101986 + (∑ i∈I, toll 677 244 14399 (403-μ i)) at ht
  omega

private theorem flint_fee52 (u:ℕ) (hu:u≤6) :
    toll 1605 263 14340 (2219-u) + toll 707 263 14340 (423-u) ≤
      (toll 707 263 14340 (1321-u) + toll 1605 263 14340 (1321-u)) + toll 1605 263 14340 (423-u) + 15650640455538*(u-2) + 40712614148061460 := by
  interval_cases u <;> decide +kernel

private theorem Data.flint52 (h : Data Γ g S T I site value F 5 1 132162 μ)
    (hc : Cuts Γ g S T F 1610 264 14341)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤6)
    (hh : 660810≤altitude 132162 F)
    (hf : (∑ i∈I, (μ i-2))+1321620 ≤ 264324+2*altitude 132162 F) : False := by
  have w : Room 5 1 712 264 14341 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=898) w hc hit 423 898 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => flint_fee52 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*31301280911076 + 1713531943128240917616 +
    (898*I.card+75423015)*368236291184 + I.card*108832922714874280 +
    (∑ i∈I, (toll 707 263 14340 (1321-μ i) + toll 1605 263 14340 (1321-μ i))) + 0 + I.card*3103111206375248 + (∑ i∈I, toll 1605 263 14340 (423-μ i)) ≤
    1745205024070407957120 + I.card*28630388232187700 + 898*I.card*559748509032 +
    I.card*39359868036134100 + (∑ i∈I, toll 1605 263 14340 (2219-μ i)) + I.card*3103111206375248 + (∑ i∈I, toll 707 263 14340 (423-μ i)) at ht
  omega

private theorem flint_fee61 (u:ℕ) (hu:u≤7) :
    toll 1118 220 11988 (1695-u) + toll 385 220 11988 (229-u) ≤
      (toll 385 220 11988 (962-u) + toll 1118 220 11988 (962-u)) + toll 1118 220 11988 (229-u) + 730610703043*Tensor.spring 6 (u) + 16526414102832660 := by
  interval_cases u <;> decide +kernel

private theorem Data.flint61 (h : Data Γ g S T I site value F 6 1 132162 μ)
    (hc : Cuts Γ g S T F 1124 221 11989)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤7)
    (hh : 792972≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.spring 6 (μ i))+9515664 ≤ 2233947+12*altitude 132162 F) : False := by
  have w : Room 6 1 391 221 11989 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=733) w hc hit 229 733 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => flint_fee61 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*8767328436516 + 278236776164123183550 +
    (733*I.card+40831845)*216671492784 + I.card*34960392643764500 +
    (∑ i∈I, (toll 385 220 11988 (962-μ i) + toll 1118 220 11988 (962-μ i))) + 0 + I.card*492425064532500 + (∑ i∈I, toll 1118 220 11988 (229-μ i)) ≤
    289065042127775522400 + I.card*6455405543041400 + 733*I.card*325932076231 +
    I.card*11908671217311000 + (∑ i∈I, toll 1118 220 11988 (1695-μ i)) + I.card*494947335487000 + (∑ i∈I, toll 385 220 11988 (229-μ i)) at ht
  omega

private theorem flint_fee62 (u:ℕ) (hu:u≤7) :
    toll 1270 260 11916 (1813-u) + toll 531 260 11916 (335-u) ≤
      (toll 531 260 11916 (1074-u) + toll 1270 260 11916 (1074-u)) + toll 1270 260 11916 (335-u) + 7450243091829*(u-3) + 18956507249448726 := by
  interval_cases u <;> decide +kernel

private theorem Data.flint62 (h : Data Γ g S T I site value F 6 1 132162 μ)
    (hc : Cuts Γ g S T F 1276 261 11917)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤7)
    (hh : 792972≤altitude 132162 F)
    (hf : (∑ i∈I, (μ i-3))+1585944 ≤ 264324+2*altitude 132162 F) : False := by
  have w : Room 6 1 537 261 11917 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=739) w hc hit 335 739 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => flint_fee62 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*14900486183658 + 636942249054343006488 +
    (739*I.card+59732175)*264278184202 + I.card*47455050618662188 +
    (∑ i∈I, (toll 531 260 11916 (1074-μ i) + toll 1270 260 11916 (1074-μ i))) + 0 + I.card*1272330477302844 + (∑ i∈I, toll 1270 260 11916 (335-μ i)) ≤
    654836673998427344208 + I.card*11332153931744256 + 739*I.card*373842072203 +
    I.card*17111121286909448 + (∑ i∈I, toll 1270 260 11916 (1813-μ i)) + I.card*1274822546715424 + (∑ i∈I, toll 531 260 11916 (335-μ i)) at ht
  omega

theorem Data.no_double {d : ℕ} (h : Data Γ g S T I site value F d 1 132162 μ)
    (hd : 5≤d) (hd' : d≤6)
    (hc : ∀D b L : ℕ,D+b*d+2*d*(L+b)≤148980 → Cuts Γ g S T F D b L)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤d+1)
    (hh : d*132162≤altitude 132162 F)
    (hf : Tensor.double_bill I μ d (altitude 132162 F) 132162) : False := by
  interval_cases d
  · rcases hf with hf|hf
    · exact h.flint51 (hc _ _ _ Dp) hit hsize hμ hh hf
    exact h.flint52 (hc _ _ _ Dp) hit hsize hμ hh hf
  rcases hf with hf|hf
  · exact h.flint61 (hc _ _ _ Dp) hit hsize hμ hh hf
  exact h.flint62 (hc _ _ _ Dp) hit hsize hμ hh hf

end Aster71.Plane.Cramer.Sieve
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
open Cramer Cramer.Sieve
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
private theorem push_sample {E : Type} [Field E] (f:k →+* E) (b:k)
    (h : 178305 ≤ (I.filter fun i => (g b).eval (site i) = value i).card) :
    178305 ≤ (I.filter fun i => ((g b).map f).eval (f (site i)) = f (value i)).card := by
  refine h.trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h₁,by rw [eval_map_apply,h₂]⟩

theorem Firm.frozen_samples (h : Firm Γ g S T I site value A B) :
    Tensor.samples I (fun i => incl k (site i)) (fun i => incl k (value i)) 132162 := by
  have hh := h.large
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1<Γ.card)
  have hn : (g a).map (incl k)≠(g b).map (incl k) :=
    fun hz => hab (h.inj ha hb (Polynomial.map_injective _ (incl k).injective hz))
  refine Tensor.sample_pair hn (by rw [natDegree_map];exact h.degrees b hb)
    (by rw [natDegree_map];exact h.degrees a ha) ?_ ?_
  · exact push_sample (incl k) b (h.hits b hb)
  exact push_sample (incl k) a (h.hits a ha)

theorem Firm.simple_den (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 5≤d) (hu : d≤6)
    (hb : (polar k B).natDegree+1=d)
    {P : (Frozen k)[X][X]} (hp : P∣polar k B) (hf : P.IsPrimitive) :
    IsRelPrime P P.derivative := by
  by_contra hn
  have hB := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  obtain ⟨U,hU,h₀,h₁,h₂⟩ := Tensor.double_divisor hB hp hf
    (fun j hj hj' => Tensor.small_degree hj (by omega)) hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hs := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ha : (polar k A).natDegree≤d := by rw [polar_natDegree];omega
  obtain ⟨h₃,h₄⟩ := polar_weights A B 132162
  have hi : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((incl k).injective hxy)
  have hc := Tensor.double_cost (value:=fun i => incl k (value i)) hl hu ha hb (polar_prime h.reduced) h₃ h₄ hh
    (fun j hj hj' => Tensor.small_degree hj (by omega)) hU h₀ h₁ h₂ hi
    (fun i _ => center_contact_pow (hμ i).1) hs h.frozen_samples h.size
  exact (h.sieve_data hd hμ).1.no_double hl hu (h.mixed_cuts hd) h.hits h.size hs hh hc

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Finset Koala29.Contact.Syl
section
open scoped Classical
section
variable {K : Type} [Field K] {U V P Q : K[X][X]} {a b : K}
  {i d e u r q w z v H N : ℕ} {g : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
def onyx : ℕ→ℕ
  | 2 => 1
  | 3 => 3
  | 4 => 7
  | 5 => 13
  | 6 => 19
  | 7 => 30
  | 8 => 38
  | _ => 0

def flake (u w : ℕ) := floorDisc 4 (floorOrd u w) (floorVert u 1 w)
def stamp (u : ℕ) := if 3≤u then u else 0

theorem onyx_local (hu : u≤8) (hw : w≤1) :
    onyx u ≤ 2*floorPole 1 u w 0 + flake u w + 4*share 4 u w := by
  interval_cases u <;> interval_cases w <;> decide +kernel

theorem stamp_local (hu : u≤8) (hw : w≤1) :
    stamp u ≤ floorPole 1 u w 0 + 4*(if w=0 then share 2 u w else 0) := by
  interval_cases u <;> interval_cases w <;> decide +kernel

def gates (I : Finset ι) (site value : ι→K) (μ : ι→ℕ) (P Q : K[X][X]) :=
  ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) (μ i-1) ∧
       Koala29.Contact.Syl.ordinary (moved (site i) (value i) Q) (μ i-1) ∧
       (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) P -
         «X»*moved (site i) (value i) Q) (μ i-1+2))

theorem line_gate (hu : U.natDegree=1) (hv : V.natDegree=4)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hP : weighted P N H) (ha : P.natDegree≤7)
    (hh : 7*N≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*V)) :
    ∃w : ι→ℕ,(∀i∈I,w i≤1) ∧ (∀i∈I,ExactAt (moved (site i) (value i) U) (w i)) ∧
      (∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) V) (floorOrd (μ i) (w i)) ∧
       vertical_order (moved (site i) (value i) V) (floorVert (μ i) 1 (w i))) ∧
      (∑ i∈I,floorPole 1 (μ i) (w i) 0)≤H+7*z := by
  choose w hw hw' using fun i : ι => pick_exact (moved_full (site i) (value i) hprim)
  simp only [moved_natDegree,hu] at hw'
  simp only [gates,_root_.map_mul,_root_.map_pow] at hc
  refine ⟨w,fun i _ => hw' i,fun i _ => hw i,?_,?_⟩
  · exact fun i h => floor_orders (by rw [moved_natDegree,hu])
      (moved_full (site i) (value i) hprim) (hw i) (hc i h).2.1
      (vertical_contact (hc i h).2.2)
  exact pole_budget (r:=3) hu hv hU hP ha hh hrel hi (value:=value)
    (fun i _ => ⟨hw' i,(hw i).low⟩) (fun i h => ⟨(hc i h).1,(hc i h).2.2⟩)

theorem onyx_budget (hu : U.natDegree=1) (hv : V.natDegree=4)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hV : weighted V N (4*N+v))
    (hd : polarDisc 4 V≠0) (he : ((3+1:ℕ):K)≠0)
    (hP : weighted P N H) (ha : P.natDegree≤7)
    (hh : 7*N+2*z+v≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*V)) (hμ : ∀i∈I,μ i≤8) :
    (∑ i∈I,onyx (μ i)) + 12*(7*N) ≤ 26*N+12*H := by
  obtain ⟨w,hw,_,hwV,hp⟩ := line_gate hu hv hprim hU hP ha (by omega) hrel hi hc
  have hs : (∑ i∈I,share 4 (μ i) (w i))≤v := by
    have hn : V.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt (by omega : 0<V.natDegree))
    have hu := hV V.natDegree (by rwa [coeff_natDegree])
    rw [coeff_natDegree,hv] at hu
    refine (charge_length hn hi ?_).trans (by omega)
    intro i h
    have h' := share_order (hwV i h).1 (hwV i h).2 4
    rwa [top_shift hv,xd_taylor] at h'
  have hdisc : (∑ i∈I,flake (μ i) (w i))≤3*(4*N+2*v) := by
    refine (charge_length hd hi ?_).trans (polarDisc_height (e:=3) hV)
    intro i h
    rw [←xd_taylor]
    have hm := polarDisc_moved (e:=3) (site i) (value i) hv he
    norm_num only at hm
    rw [←hm]
    exact floor_disc (e:=3) (hwV i h).1 (hwV i h).2
  have h₄ := sum_le_sum (s:=I) (fun i h => onyx_local (hμ i h) (hw i h))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at h₄
  omega

end
section
theorem stamp_budget (hu : U.natDegree=1) (hv : V.natDegree=2)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hV : weighted V N (2*N+v))
    (hP : weighted P N H) (ha : P.natDegree≤7)
    (hh : 7*N+4*z+v≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*(U^2*V))) (hμ : ∀i∈I,μ i≤8) :
    (∑ i∈I,stamp (μ i)) + 5*(7*N) ≤ 7*N+5*H := by
  have hU₀ := ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)
  have hV₀ := ne_zero_of_natDegree_gt (by omega : 0<V.natDegree)
  have hx : (U^2*V).natDegree=4 := by rw [natDegree_mul (pow_ne_zero 2 hU₀) hV₀,natDegree_pow,hu,hv]
  obtain ⟨w,hw,hwU,hwV,hp⟩ := line_gate hu hx hprim hU hP ha (by omega) hrel hi hc
  have hs : (∑ i∈I,if w i=0 then share 2 (μ i) (w i) else 0)≤v := by
    have hn := leadingCoeff_ne_zero.mpr hV₀
    have hu' := hV V.natDegree (by rwa [coeff_natDegree])
    rw [coeff_natDegree,hv] at hu'
    refine (charge_length hn hi ?_).trans (by omega)
    intro i h
    split
    · rename_i hz
      have h₁ := hwV i h
      have h₂ := hwU i h
      rw [hz] at h₁ h₂ ⊢
      simp only [_root_.map_mul,_root_.map_pow,floorOrd,floorVert,mul_zero,Nat.sub_zero,
        if_true] at h₁
      have ho := floor_orders (m:=μ i) (by rw [moved_natDegree,hu])
        (moved_full (site i) (value i) hprim) h₂ h₁.1 h₁.2
      have h' := share_order ho.1 ho.2 2
      rwa [top_shift hv,xd_taylor] at h'
    exact by simp
  have h₄ := sum_le_sum (s:=I) (fun i h => stamp_local (hμ i h) (hw i h))
  rw [sum_add_distrib,←mul_sum] at h₄
  omega

theorem stamp_from (ha : P.natDegree≤7) (hb : Q.natDegree=6) (hrel : IsRelPrime P Q)
    (hP : weighted P N H) (hQ : weighted Q N (H-N)) (hh : 7*N≤H)
    (hu : U.natDegree=1) (hprim : U.IsPrimitive) (hD : U^4∣Q)
    (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P Q) (hμ : ∀i∈I,μ i≤8) :
    (∑ i∈I,stamp (μ i)) + 5*(7*N) ≤ 7*N+5*H := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  have hn' := ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)
  have hrel' := hrel.symm.of_dvd_left ((dvd_pow_self _ (by decide : 4≠0)).trans hD)
  obtain ⟨V,he⟩ := hD
  rw [show 4=2+2 from rfl,pow_add,mul_assoc] at he
  subst Q
  have hV := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  rw [natDegree_mul (pow_ne_zero _ hn') (right_ne_zero_of_mul hn),
    natDegree_mul (pow_ne_zero _ hn') hV,natDegree_pow,hu] at hb
  have hv : V.natDegree=2 := by omega
  have hw := crest_weighted_iff.mpr hQ
  rw [pow_two,crest_mul (mul_ne_zero hn' hn') (mul_ne_zero (mul_ne_zero hn' hn') hV),
    crest_mul (mul_ne_zero hn' hn') hV,crest_mul hn' hn'] at hw
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hn')
  obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hV)
  rw [hu] at hz
  rw [hv] at hv'
  rw [hz,hv'] at hw
  exact stamp_budget hu hv hprim (crest_weighted_iff.mp hz.le) (crest_weighted_iff.mp hv'.le)
    hP ha (by omega) hrel' hi hc hμ

end
end
section
variable {K : Type} [Field K] {U V P Q : K[X][X]} {a b : K}
  {u r q w z v H N t : ℕ} {g : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
def cube : ℕ→ℕ
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | 6 => 8
  | 7 => 14
  | 8 => 14
  | _ => 0

def cubeVert (u w t : ℕ) := max w (if t=0 then (u+1)/2 else 0)

theorem cube_local (hu : u≤8) (hw : w≤3)
    (hx : floorOrd u w≤t) (hk : cubeVert u w t≤3) :
    cube u ≤ 6*t+floorDisc 3 w (cubeVert u w t)+(if 3≤cubeVert u w t then 2 else 0) := by
  unfold cubeVert at *
  by_cases ht : t=0
  · subst t
    unfold floorOrd at hx
    interval_cases u <;> interval_cases w <;> norm_num [cube,floorDisc] at * <;> omega
  simp only [if_neg ht,max_eq_left (Nat.zero_le _)] at *
  unfold floorOrd at hx
  interval_cases w <;> interval_cases u <;> norm_num [cube,floorDisc] at * <;> omega

theorem cube_station (hu : U.natDegree=3) (hv : V.natDegree=0)
    (hf : fiber U≠0) (hw : ExactAt U w) (hn : V≠0)
    (ho : Koala29.Contact.Syl.ordinary (U^2*V) (u-1)) (hk : vertical_order (U^2*V) u)
    (ht : t=V.leadingCoeff.rootMultiplicity 0) :
    floorOrd u w≤t ∧ cubeVert u w t≤3 ∧ vertical_order U (cubeVert u w t) := by
  have hV := (floor_orders hu hf hw ho hk).1
  have hr : V.coeff 0=V.leadingCoeff := by rw [←hv,coeff_natDegree]
  have hs : V.coeff 0≠0 := by rw [hr];exact leadingCoeff_ne_zero.mpr hn
  have h₀ := hV 0
  rw [Nat.sub_zero] at h₀
  have hd : vertical_order U (cubeVert u w t) := by
    rw [vertical_equiv,cubeVert]
    have h := ordinary_fiber hw.low
    by_cases hz : t=0
    · rw [if_pos hz]
      have hv' : fiber V≠0 := by
        intro he
        have hy := (rootMultiplicity_pos hs (x:=0)).mpr (by
          rw [IsRoot,← coeff_zero_eq_eval_zero,← fiber_coeff,he,coeff_zero])
        rw [hr,←ht,hz] at hy
        omega
      rw [vertical_equiv,pow_two,fiber_mul,fiber_mul] at hk
      have h₂ := (le_rootMultiplicity_iff (a:=0) (n:=u)
        (mul_ne_zero (mul_ne_zero hf hf) hv')).mpr (by rwa [map_zero,sub_zero])
      have h₃ := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (fiber V) 0) hv'
      rw [map_zero,sub_zero,natDegree_X_pow] at h₃
      have h₄ : (fiber V).natDegree≤V.natDegree := natDegree_map_le
      rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf hf) hv'),
        rootMultiplicity_mul (mul_ne_zero hf hf)] at h₂
      have h₅ := (le_rootMultiplicity_iff (a:=0) (n:=w) hf).mpr (by rwa [map_zero,sub_zero])
      simpa using (le_rootMultiplicity_iff (a:=0) hf).mp
        (by omega : max w ((u+1)/2)≤(fiber U).rootMultiplicity 0)
    rwa [if_neg hz,max_eq_left (Nat.zero_le _)]
  have he := natDegree_le_of_dvd (vertical_equiv.mp hd) hf
  rw [natDegree_X_pow] at he
  refine ⟨?_,he.trans (natDegree_map_le.trans hu.le),hd⟩
  rw [ht,←hr,le_rootMultiplicity_iff hs,map_zero,sub_zero]
  exact h₀
end
section
theorem through_hit (h : Koala29.Contact.Syl.ordinary (moved a b P) 1) (hg : g.eval a=b) :
    «X»-C a ∣ P.eval g := by
  have hv : «X» ∣ taylor a g-C b := by rw [X_dvd_iff,coeff_sub,taylor_coeff_zero,hg,coeff_C_zero,sub_self]
  rw [←pow_one («X»-C a),←xd_taylor,←center_eval _ _ b,eval_eq_sum]
  refine Finset.dvd_sum fun j _ => ?_
  have hx := mul_dvd_mul (h j) (pow_dvd_pow_of_dvd hv j)
  rw [←pow_add] at hx
  exact (pow_dvd_pow _ (by omega)).trans hx

theorem hit_lines (h : samples I site value N)
    (hp : P.natDegree=1) (hw : weighted P N (1*N+z))
    (hs : I.card≤262144) (hi : Set.InjOn site ↑I)
    (hc : ∀i∈I,3≤ρ i → Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) 1) :
    (∑ i∈I, if 3≤ρ i then 2 else 0) ≤ 2*(N+z+83839) := by
  obtain ⟨g,hg,hn,hh⟩ := h P hp
  let f i : ℕ := if 3≤ρ i ∧ g.eval (site i)=value i then 1 else 0
  let h₀ i : ℕ := if g.eval (site i)=value i then 1 else 0
  have h₁ : (∑ i∈I,f i)≤1*N+z := by
    refine (charge_length hn hi ?_).trans (center_bound hw hg)
    intro i h
    unfold f
    split
    · rename_i ht
      rw [pow_one]
      exact through_hit (hc i h ht.1) ht.2
    simp
  have h₂ : (∑ i∈I, h₀ i)=(I.filter fun i => g.eval (site i)=value i).card := by
    unfold h₀
    rw [←sum_filter];simp
  have h₃ := sum_le_sum (s:=I) fun i _ =>
    show (if 3≤ρ i then 2 else 0)+2*h₀ i≤2*f i+2 by
      by_cases hj : g.eval (site i)=value i <;> by_cases hk : 3≤ρ i <;> simp [f,h₀,hj,hk]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,smul_eq_mul] at h₃
  omega

theorem cube_budget (hu : U.natDegree=3) (hv : V.natDegree=0)
    (hprim : U.IsPrimitive) (hn : V≠0) (hU : weighted U N (3*N+z))
    (hV : weighted V N (0*N+v)) (hd : polarDisc 3 U≠0) (he : ((2+1:ℕ):K)≠0)
    (hh : 7*N+2*z+v≤H) (hi : Set.InjOn site ↑I)
    (hc : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) (U^2*V)) (μ i-1) ∧
       vertical_order (moved (site i) (value i) (U^2*V)) (μ i))
    (hμ : ∀i∈I,μ i≤8) (hs : samples I site value N) (hsize : I.card≤262144) :
    (∑ i∈I,cube (μ i)) + 6*(7*N) ≤ 6*N+2*(N+83839)+6*H := by
  choose w hw hw' using fun i : ι => pick_exact (moved_full (site i) (value i) hprim)
  simp only [moved_natDegree,hu] at hw'
  simp only [_root_.map_mul,_root_.map_pow] at hc
  let t i := (taylor (site i) V.leadingCoeff).rootMultiplicity 0
  let k i := cubeVert (μ i) (w i) (t i)
  have hj (i) (h : i∈I) : floorOrd (μ i) (w i)≤t i ∧ k i≤3 ∧
      vertical_order (moved (site i) (value i) U) (k i) := by
    have hx := top_shift hv (site i) (value i)
    have hv' : (moved (site i) (value i) V).natDegree=0 := by rw [moved_natDegree,hv]
    nth_rw 1 [←hv'] at hx
    rw [coeff_natDegree] at hx
    have hn' := mt (taylor_eq_zero (site i) V.leadingCoeff).mp (leadingCoeff_ne_zero.mpr hn)
    rw [←hx] at hn'
    exact cube_station (by rw [moved_natDegree,hu]) hv' (moved_full _ _ hprim) (hw i)
      (leadingCoeff_ne_zero.mp hn') (hc i h).1 (hc i h).2 (by rw [hx])
  have h₁ : (∑ i∈I,t i) ≤ v := by
    have h₀ := leadingCoeff_ne_zero.mpr hn
    have hh := hV V.natDegree (by rwa [coeff_natDegree])
    rw [coeff_natDegree,hv,zero_mul] at hh
    refine (charge_length h₀ hi ?_).trans (by omega)
    intro i _
    rw [←xd_taylor]
    simpa [t] using pow_rootMultiplicity_dvd (taylor (site i) V.leadingCoeff) 0
  have h₂ : (∑ i∈I,floorDisc 3 (w i) (k i))≤2*(3*N+2*z) := by
    refine (charge_length hd hi ?_).trans (polarDisc_height (e:=2) hU)
    intro i h
    rw [←xd_taylor]
    have hm := polarDisc_moved (e:=2) (site i) (value i) hu he
    norm_num only at hm
    rw [←hm]
    exact floor_disc (e:=2) (hw i).low (hj i h).2.2
  have h₃ := hit_lines (ρ:=k) hs (center_line (e:=2) hu he)
    (center_weight hU) hsize hi (fun i h ht => center_pass (fun j hj' => (hj i h).2.2 j (by omega)))
  have h₄ := sum_le_sum (s:=I) (fun i h => cube_local (hμ i h) (hw' i) (hj i h).1 (hj i h).2.1)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at h₄
  unfold k at h₂ h₃
  omega

end
section
def plate (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) : Prop :=
  (∑ i∈I,onyx (μ i)) + 12*(7*N) ≤ 26*N+12*H ∨
  (∑ i∈I,(μ i-4))+2*(7*N)≤2*N+2*H ∨
  (∑ i∈I,cube (μ i)) + 6*(7*N) ≤ 6*N+2*(N+83839)+6*H ∨
  (∑ i∈I,stamp (μ i)) + 5*(7*N) ≤ 7*N+5*H

theorem plate_cost (ha : P.natDegree≤7) (hb : Q.natDegree=6)
    (hp : IsRelPrime P Q) (hw : weighted P N H) (hw' : weighted Q N (H-N))
    (hh : 7*N≤H) (hcast : ∀j:ℕ, 0<j → j≤7 → (j:K)≠0)
    (hu : 0<U.natDegree) (hsq : U^2∣Q)
    (hi : Set.InjOn site ↑I) (hc : gates I site value μ P Q)
    (hμ : ∀i∈I,μ i≤8) (hs : samples I site value N) (hsize : I.card≤262144) :
    plate I μ H N := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  obtain ⟨R,V,hQ,hR,hV⟩ := peel_square hn
  have h₀ : R^2*V ≠ 0 := hQ ▸ hn
  have h₁ := left_ne_zero_of_mul h₀
  have h₂ := right_ne_zero_of_mul h₀
  have hr : R≠0 := fun hz => h₁ (by rw [hz,zero_pow Dp])
  have hd := hb
  rw [hQ,natDegree_mul h₁ h₂,natDegree_pow] at hd
  have hpos : 0<R.natDegree := by
    by_contra! hx
    have hy : IsUnit R := by
      have he := eq_C_of_natDegree_eq_zero (show R.natDegree=0 by omega)
      rw [he]
      exact isUnit_C.mpr (hR _ (by rw [←he]))
    have hv : Q∣V := by
      rw [hQ]
      exact (mul_dvd_mul_right ((hy.pow 2).dvd : R^2∣1) V).trans (by rw [one_mul])
    exact (ne_of_gt hu) (hV U (hsq.trans hv))
  by_cases hfree : IsRelPrime R R.derivative
  · have hrel := hp.symm.of_dvd_left
      (show R ∣ Q by rw [hQ];exact (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right ..))
    rw [hQ] at hw' hc
    obtain ⟨z,v,hU,hV',hz⟩ := crest_split hr h₂ hw'
    rw [hd] at hz
    have h₃ : 7*N+2*z+v≤H := by omega
    have h₄ : R.natDegree≤3 := by omega
    have h₅ : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) (R^2*V)) (μ i-1) ∧
      vertical_order (moved (site i) (value i) (R^2*V)) (μ i) :=
      fun i h => ⟨(hc i h).2.1,vertical_contact (hc i h).2.2⟩
    by_cases h₆ : R.natDegree=1
    · left
      have hv : V.natDegree=4 := by omega
      rw [h₆] at hU
      rw [hv] at hV'
      have ht := polarDisc_free (e:=3) hv Dp
        (fun j hj hj' => hcast j hj (by omega)) hV
      exact onyx_budget h₆ hv hR hU hV' ht (hcast _ Dp Dp) hw ha h₃ hrel hi hc hμ
    by_cases h₇ : R.natDegree=2
    · right;left
      have hv : V.natDegree=2 := by omega
      rw [h₇] at hU
      rw [hv] at hV'
      exact twin_budget h₇ hv (hcast _ Dp Dp) hfree h₂ hU hV' h₃ hi h₅ hμ
    right;right;left
    have h₈ : R.natDegree=3 := by omega
    have hv : V.natDegree=0 := by omega
    rw [h₈] at hU
    rw [hv] at hV'
    have ht := (simple_axis Dp h₈ (hcast _ Dp Dp) hfree).2.1
    exact cube_budget h₈ hv hR h₂ hU hV' ht (hcast _ Dp Dp) h₃ hi h₅ hμ hs hsize
  right;right;right
  obtain ⟨L,hL,hL',_,hl⟩ := double_divisor hr dvd_rfl hR
    (fun j hj hj' => hcast j hj (by omega)) hfree
  have hl' := natDegree_le_of_dvd hl hr
  rw [natDegree_pow] at hl'
  have hx : L^4∣Q := by
    rw [hQ,show 4=2*2 by decide,pow_mul]
    exact (pow_dvd_pow_of_dvd hl 2).trans (dvd_mul_right ..)
  exact stamp_from ha hb hp hw hw' hh (by omega) hL' hx hi hc hμ

end
end
section
variable {K : Type} [Field K] {U V P Q : K[X][X]} {a b : K}
  {d u r q w z v H N t s : ℕ} {g : K[X]}
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def sand (d u : ℕ) :=
  if d=5 then [0,0,20,60,102,150,210].getD u 0
  else if d=6 then [0,0,18,54,99,153,216,288].getD u 0
  else [0,0,16,48,96,146,212,286,370].getD u 0

def residualDisc (d u w v t : ℕ) :=
  floorDisc (d-2) v (if t=0 then u-w else 0)

private theorem sand_check : ∀d : Fin 8, 5≤d.val → ∀u : Fin 9, u.val≤d.val+1 →
    ∀w : Fin 2, ∀v : Fin 6, v.val≤d.val-2 → ∀b : Bool,
    (b=true → u.val-1≤w.val+v.val ∧ u.val-w.val≤d.val-2 ∧ (v.val=0 → u.val≤w.val)) →
    let m := if b then 0 else max 1 (u.val-1-w.val-v.val)
    sand d u ≤ 18*(u.val*w.val)+(15-d.val)*residualDisc d u w v m+
      6*d.val*(m+(u.val-2*w.val-v.val)) := by
  decide +kernel

theorem sand_local (hd : 5≤d) (hd' : d≤7) (hu : u≤d+1)
    (hw : w≤1) (hv : v≤d-2) (ht : u-1≤t+(w+v))
    (hs : u≤s+(2*w+v))
    (h₀ : t=0 → u-w≤d-2 ∧ (v=0 → u≤w)) :
    sand d u ≤ 18*(u*w)+(15-d)*residualDisc d u w v t+6*d*(t+s) := by
  have h := sand_check ⟨d,by omega⟩ hd ⟨u,by omega⟩ hu ⟨w,by omega⟩ ⟨v,by omega⟩ hv
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact (h true (fun _ => ⟨by omega,h₀ rfl⟩)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simp;omega)) _)
  have h₁ := h false (by simp)
  simp only [Bool.false_eq_true,if_false,residualDisc,show max 1 (u-1-w-v)≠0 by omega,
    if_neg hz] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem exact_le (hx : ExactAt P w) (hh : Koala29.Contact.Syl.ordinary P u) : u≤w := by
  by_contra! h
  exact hx.high (fun i => (pow_dvd_pow _ (by omega : w+1-i≤u-i)).trans (hh i))

theorem vertical_linear (hp : U.natDegree=1) (hf : fiber U≠0)
    (hw : ExactAt U w) (hh : vertical_order (U*V) u) :
    vertical_order V (u-w) := by
  have ha : ¬ «X»^(w+1) ∣ fiber U := by
    intro he
    by_cases hz : w=0
    · apply hw.high
      have he' := vertical_equiv.mpr he
      intro j
      by_cases hj : j=0
      · rw [hz,hj,Nat.sub_zero,pow_one]
        exact he' 0 (by omega)
      rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
      exact one_dvd _
    have hx := (natDegree_le_of_dvd he hf).trans natDegree_map_le
    rw [natDegree_X_pow,hp] at hx
    omega
  rw [vertical_equiv,fiber_mul] at hh
  rw [vertical_equiv]
  obtain ⟨«Z»,hZ⟩ := ordinary_fiber hw.low
  rw [hZ,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at ha
  rw [hZ,mul_assoc] at hh
  by_cases hu : u≤w
  · rw [Nat.sub_eq_zero_of_le hu,pow_zero]
    exact one_dvd _
  have hv : «X»^(w+(u-w)) ∣ «X»^w*(«Z»*fiber V) := by rwa [Nat.add_sub_of_le (by omega)]
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hv
  exact prime_X.pow_dvd_of_dvd_mul_left _ ha hv

theorem linear_result (hu : U.natDegree≤1) (hv : V.natDegree+2≤d)
    (hw : w≤1) (hU : Koala29.Contact.Syl.ordinary U w)
    (h : 0<u → Koala29.Contact.Syl.ordinary (C «X»*P-«X»*(U*V)) (u-1+2)) :
    «X»^(u*w) ∣ resultant U P 1 d := by
  by_cases h₀ : u=0 ∨ w=0
  · rcases h₀ with h₀|h₀ <;> simp [h₀]
  have he := order_resultant (q:=d) hw hU (h (by omega))
  have hd : (-(«X»*V)).natDegree+1≤d := by
    rw [natDegree_neg]
    have hx := natDegree_mul_le (p:=(«X»:K[X][X])) (q:=V)
    rw [natDegree_X] at hx
    omega
  rw [show C «X»*P-«X»*(U*V)=C «X»*P+U*(-(«X»*V)) by ring,
    resultant_add_mul_right _ _ _ _ _ hd hu,resultant_C_mul_right,pow_one,
    show w=1 by omega,one_mul,show u-1+2=u+1 by omega,pow_succ',
    mul_dvd_mul_iff_left X_ne_zero] at he
  rwa [show w=1 by omega,mul_one]

end
section
variable {K : Type} [Field K] {U V P Q : K[X][X]} {a b : K}
  {d u r q w z v H N t s : ℕ} {F G E : K[X]}
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
def sandTest (d : ℕ) (U V P : K[X][X]) (F E : K[X]) :=
  (resultant U P 1 d)^18 * (polarDisc (d-2) V)^(15-d) * (F*E)^(6*d)

theorem sand_order (hd : 5≤d) (hd' : d≤7)
    (hU : U.natDegree=1) (hV : V.natDegree=d-2) (ha : P.natDegree≤d)
    (hprim : U.IsPrimitive) (hprim' : V.IsPrimitive)
    (he : ((d-2:ℕ):K)≠0) (hF : F*G≠0) (hE : E≠0)
    (hg : G.eval a≠0) (hμ : u≤d+1)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C (F*G)*(U*V))) (u-1))
    (hD : Koala29.Contact.Syl.ordinary (moved a b (C E*(U^2*V))) u)
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b P-«X»*moved a b (C (F*G)*(U*V))) (u-1+2)) :
    («X»-C a)^(sand d u) ∣ sandTest d U V P F E := by
  let t := F.rootMultiplicity a
  let s := E.rootMultiplicity a
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hprim)
  obtain ⟨v,hv,hv'⟩ := pick_exact (moved_full a b hprim')
  rw [moved_natDegree,hU] at hw'
  rw [moved_natDegree,hV] at hv'
  have hh : (F*G).rootMultiplicity a=t := by
    rw [rootMultiplicity_mul hF,rootMultiplicity_eq_zero (show ¬G.IsRoot a from hg),add_zero]
  have hx := xd_exact hF a
  rw [hh] at hx
  have h₁ := (ExactAt.cast hx.1 hx.2).mul (hw.mul hv)
  have hy := xd_exact hE a
  have h₂ := (ExactAt.cast hy.1 hy.2).mul ((hw.pow 2).mul hv)
  simp only [_root_.map_mul (moved a b),_root_.map_pow (moved a b),moved_cast] at hB hD hc
  have ht : u-1≤t+(w+v) := exact_le h₁ hB
  have hs : u≤s+(2*w+v) := exact_le h₂ hD
  have h₃ (hz : t=0) : vertical_order (moved a b V) (u-w) :=
    vertical_linear (by rw [moved_natDegree,hU]) (moved_full _ _ hprim) hw
      (vertical_scalar hF (vertical_contact hc) (hh.trans hz))
  have hloc : t=0 → u-w≤d-2 ∧ (v=0 → u≤w) := by
    intro hz
    refine ⟨vertical_cap (by rw [moved_natDegree,hV]) (prim_moved hprim' a b) (h₃ hz),?_⟩
    intro hv₀
    by_contra! hn
    apply hv.high
    intro j
    by_cases hj : j=0
    · rw [hj,hv₀,Nat.sub_zero,pow_one]
      exact h₃ hz 0 (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _
  have hx₁ : («X»-C a)^(u*w) ∣ resultant U P 1 d := by
    have hx := moved_resultant (R:=U) a b ha
    rw [hU] at hx
    rw [←xd_taylor,←hx]
    simp only [show C (taylor a (F*G))*(moved a b U*moved a b V)=
        moved a b U*(C (taylor a (F*G))*moved a b V) by ring] at hc
    exact linear_result (by rw [moved_natDegree,hU]) ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
      (by rw [moved_natDegree,hV];omega)) hw' hw.low hc
  have hx₂ : («X»-C a)^(residualDisc d u w v t) ∣ polarDisc (d-2) V := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-2 ≠0)
    rw [hr] at he hV
    rw [←xd_taylor,residualDisc,hr,←polarDisc_moved a b hV he]
    refine floor_disc hv.low ?_
    split
    · exact h₃ ‹_›
    exact fun j hj => (by omega)
  have hx₃ : («X»-C a)^(t+s)∣F*E := by
    rw [pow_add]
    exact mul_dvd_mul (pow_rootMultiplicity_dvd ..) (pow_rootMultiplicity_dvd ..)
  have hp := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hx₁ 18)
    (pow_dvd_pow_of_dvd hx₂ (15-d))) (pow_dvd_pow_of_dvd hx₃ (6*d))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,
    mul_comm (u*w),mul_comm (residualDisc d u w v t),mul_comm (t+s)] at hp
  exact (pow_dvd_pow _ (sand_local hd hd' hμ hw' hv' ht hs hloc)).trans hp

end
section
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
theorem crest_scalar (N : ℕ) (hF : F≠0) : F.natDegree ≤ crest N (C F) := by
  have h := (crest_weighted_iff (N:=N) (P:=C F)).mp le_rfl 0 (by rwa [coeff_C_zero])
  simpa using h

def sandBill (I : Finset ι) (μ : ι→ℕ) (d H N : ℕ) :=
  (∑i∈I,sand d (μ i)) + (18+12*d)*(d*N) ≤
    (18*d+(15-d)*(d-2)*(d-3))*N + (18+12*d)*H

theorem sand_budget (hd : 5≤d) (hd' : d≤7)
    (hU : U.natDegree=1) (hV : V.natDegree=d-2) (ha : P.natDegree≤d)
    (hprim : U.IsPrimitive) (hprim' : V.IsPrimitive)
    (he : ((d-2:ℕ):K)≠0) (hF : F*G≠0) (hE : E≠0)
    (hdisc : polarDisc (d-2) V≠0) (hrel : IsRelPrime U P)
    (hH : d*N≤H) (hP : weighted P N H)
    (hB : weighted (C (F*G)*(U*V)) N (H-N))
    (hD : weighted (C E*(U^2*V)) N (H+G.natDegree))
    (hi : Set.InjOn site ↑I) (hg : ∀i∈I,G.eval (site i)≠0)
    (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ P (C (F*G)*(U*V)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (C E*(U^2*V))) (μ i)) :
    sandBill I μ d H N := by
  have hu := ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)
  have hv := ne_zero_of_natDegree_gt (by omega : 0<V.natDegree)
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<U.natDegree) ha hrel
  rw [hU] at hr
  have hn : sandTest d U V P F E≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hdisc))
      (pow_ne_zero _ (mul_ne_zero (left_ne_zero_of_mul hF) hE))
  have hfee : (∑i∈I,sand d (μ i)) ≤ (sandTest d U V P F E).natDegree :=
    charge_length hn hi (fun i h => sand_order hd hd' hU hV ha hprim hprim' he hF hE
      (hg i h) (hμ i h) (hc i h).2.1 (hm i h) (hc i h).2.2)
  rw [sandTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hdisc))
    (pow_ne_zero _ (mul_ne_zero (left_ne_zero_of_mul hF) hE)),
    natDegree_mul (pow_ne_zero _ hr) (pow_ne_zero _ hdisc),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_mul (left_ne_zero_of_mul hF) hE] at hfee
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hF) (mul_ne_zero hu hv),crest_mul hu hv] at h₁
  rw [pow_two,crest_mul (C_ne_zero.mpr hE) (mul_ne_zero (mul_ne_zero hu hu) hv),
    crest_mul (mul_ne_zero hu hu) hv,crest_mul hu hu] at h₂
  have h₃ := crest_scalar N hF
  rw [natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)] at h₃
  have h₄ := crest_scalar N hE
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hu)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hv)
  rw [hU] at hx
  rw [hV] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  rw [hz] at hP
  have h₅ := degree_resultant (crest_weighted_iff.mp hx.le) hP
  rw [one_mul,←hz] at h₅
  have h₆ : (polarDisc (d-2) V).natDegree ≤ (d-3)*((d-2)*N+2*y) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-2≠0)
    rw [hr] at hy
    rw [hr,show d-3=r by omega]
    exact polarDisc_height (e:=r) (crest_weighted_iff.mp hy.le)
  unfold sandBill
  interval_cases d <;> omega

end
end
section
variable {K : Type} [Field K] {P Q L «Z» : K[X][X]} {a b : K}
  {d u r q w z v H N t s : ℕ} {F G E : K[X]}
section
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
theorem shared_line (hd : 5≤d) (hd' : d≤7)
    (hQ : Q.natDegree=d-1) (ha : P.natDegree≤d)
    (he : ((d-2:ℕ):K)≠0) (hF : F*G≠0)
    (hq : Q.IsPrimitive) (hfree : IsRelPrime Q Q.derivative)
    (hrel : IsRelPrime Q P)
    (hH : d*N≤H) (hP : weighted P N H)
    (hB : weighted (C (F*G)*Q) N (H-N))
    (hD : weighted (Q*L) N (H+G.natDegree))
    (hL : Q*L≠0) (hl : (Q*L).natDegree≤d)
    (hi : Set.InjOn site ↑I) (hg : ∀i∈I,G.eval (site i)≠0)
    (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ P (C (F*G)*Q))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L)) (μ i))
    (hbad : ¬IsRelPrime Q L) :
    sandBill I μ d H N := by
  by_contra hn
  apply hbad
  intro W hW hW'
  by_contra h₀
  have hw : 0<W.natDegree := by
    by_contra! hz
    have hx := eq_C_of_natDegree_eq_zero (show W.natDegree=0 by omega)
    apply h₀
    rw [hx] at hW ⊢
    exact isUnit_C.mpr (hq _ hW)
  have hw' : W.IsPrimitive := fun f hf => hq _ (hf.trans hW)
  have hr := hrel.of_dvd_left hW
  obtain ⟨V,hv⟩ := hW
  obtain ⟨R,hr'⟩ := hW'
  have hq₀ := left_ne_zero_of_mul hL
  have hl₀ := right_ne_zero_of_mul hL
  rw [natDegree_mul hq₀ hl₀,hQ] at hl
  rw [hv] at hq₀
  rw [hr'] at hl₀
  rw [hv,natDegree_mul (left_ne_zero_of_mul hq₀) (right_ne_zero_of_mul hq₀)] at hQ
  rw [hr',natDegree_mul (left_ne_zero_of_mul hl₀) (right_ne_zero_of_mul hl₀)] at hl
  have hR := eq_C_of_natDegree_eq_zero (show R.natDegree=0 by omega)
  have hE := right_ne_zero_of_mul hl₀
  rw [hR,C_ne_zero] at hE
  have hv' : V.natDegree=d-2 := by omega
  have hV : IsRelPrime V V.derivative := by
    rw [hv,derivative_mul] at hfree
    intro T hT hT'
    exact hfree (dvd_mul_of_dvd_right hT _) (dvd_add
      (dvd_mul_of_dvd_right hT _) (dvd_mul_of_dvd_right hT' _))
  obtain ⟨hvp,hdisc,_⟩ := simple_axis (by omega : 2≤d-2) hv' he hV
  have hm' : Q*L=C (R.coeff 0)*(W^2*V) := by
    rw [hv,hr',←hR]
    ring
  rw [hm'] at hD hm
  rw [hv] at hB hc
  exact hn (sand_budget hd hd' (by omega : W.natDegree=1) hv' ha hw' hvp he hF hE
    hdisc hr hH hP hB hD hi hg hμ hc hm)

theorem strip_scale (hq : Q.IsPrimitive) (h : «Z»*C E=Q*L) (hn : «Z»*C E≠0) :
    ∃ M, «Z»=Q*M ∧ (IsRelPrime Q M → IsRelPrime Q L) := by
  have hE := prim_relConst hq (C_ne_zero.mp (right_ne_zero_of_mul hn))
  have hQ : Q≠0 := by rw [h] at hn; exact left_ne_zero_of_mul hn
  obtain ⟨M,hM⟩ := hE.dvd_of_dvd_mul_right (show Q∣«Z»*C E by rw [h];exact dvd_mul_right ..)
  rw [hM,mul_assoc,mul_right_inj' hQ] at h
  exact ⟨M,hM,fun h₁ => h ▸ h₁.mul_right hE⟩

end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
theorem exact_cut (hw : ExactAt Q w) (hu : Koala29.Contact.Syl.ordinary (Q*L) u) :
    Koala29.Contact.Syl.ordinary L (u-w) := by
  rw [ordinary_iff,zoom_mul] at hu
  rw [ordinary_iff]
  let p : K[X][X] := C «X»
  have h₀ : Prime p := prime_C_iff.mpr prime_X
  have hx : ¬p^(w+1)∣zoom Q := mt ordinary_iff.mpr hw.high
  obtain ⟨V,hV⟩ := ordinary_iff.mp hw.low
  rw [hV,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ h₀.ne_zero)] at hx
  rw [hV,mul_assoc] at hu
  by_cases hh : u≤w
  · rw [Nat.sub_eq_zero_of_le hh,pow_zero]
    exact one_dvd _
  have hm : p^(w+(u-w))∣p^w*(V*zoom L) := by rwa [Nat.add_sub_of_le (by omega)]
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ h₀.ne_zero)] at hm
  exact h₀.pow_dvd_of_dvd_mul_left _ hx hm

def bay (u : ℕ) := [0,0,8,24,48,80,119,192,246].getD u 0

def bayDisc (u w t : ℕ) := floorDisc 6 w (if t=0 then u else 0)

theorem bay_local (hu : u≤8) (hw : w≤6) (ht : u-1≤t+w)
    (hz : t=0 → u≤6 ∧ (w=0 → u=0)) :
    bay u ≤ 4*bayDisc u w t + 7*(w*(u-w)) + 42*t := by
  by_cases h₀ : t=0
  · obtain ⟨h₁,h₂⟩ := hz h₀
    subst t
    interval_cases u <;> interval_cases w <;> first | decide +kernel | omega
  simp only [bayDisc,if_neg h₀]
  interval_cases u <;> interval_cases w <;> norm_num [bay,floorDisc] <;> omega

def bayTest (Q L : K[X][X]) (F : K[X]) :=
  (polarDisc 6 Q)^4 * (resultant Q L 6 1)^7 * F^42

theorem bay_order (hQ : Q.natDegree=6) (hL : L.natDegree≤1)
    (hprim : Q.IsPrimitive)
    (he : ((6:ℕ):K)≠0) (hF : F*G≠0)
    (hg : G.eval a≠0) (hμ : u≤8)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C (F*G)*Q)) (u-1))
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*L)) u)
    (hc : vertical_order (moved a b (C (F*G)*Q)) u) :
    («X»-C a)^(bay u) ∣ bayTest Q L F := by
  let t := F.rootMultiplicity a
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hprim)
  rw [moved_natDegree,hQ] at hw'
  have hh : (F*G).rootMultiplicity a=t := by
    rw [rootMultiplicity_mul hF,rootMultiplicity_eq_zero (show ¬G.IsRoot a from hg),add_zero]
  have hx := xd_exact hF a
  rw [hh] at hx
  have h₁ := (ExactAt.cast hx.1 hx.2).mul hw
  simp only [_root_.map_mul (moved a b),moved_cast] at hB hD hc
  have ht : u-1≤t+w := exact_le h₁ hB
  have h₃ (hz : t=0) : vertical_order (moved a b Q) u := vertical_scalar hF hc (hh.trans hz)
  have hloc : t=0 → u≤6 ∧ (w=0 → u=0) := by
    intro hz
    refine ⟨vertical_cap (by rw [moved_natDegree,hQ]) (prim_moved hprim a b) (h₃ hz),?_⟩
    intro hw₀
    by_contra! hn
    apply hw.high
    intro j
    by_cases hj : j=0
    · rw [hj,hw₀,Nat.sub_zero,pow_one]
      exact h₃ hz 0 (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _
  have hx₁ : («X»-C a)^(bayDisc u w t) ∣ polarDisc 6 Q := by
    rw [←xd_taylor,bayDisc,←polarDisc_moved a b (e:=5) hQ he]
    refine floor_disc hw.low ?_
    split
    · exact h₃ ‹_›
    exact fun j hj => (by omega)
  have hx₂ : («X»-C a)^(w*(u-w)) ∣ resultant Q L 6 1 := by
    have hx := moved_resultant (R:=Q) a b hL
    rw [hQ] at hx
    rw [←xd_taylor,←hx]
    exact order_resultant hw' hw.low (exact_cut hw hD)
  have hx₃ : («X»-C a)^t∣F := pow_rootMultiplicity_dvd ..
  have hp := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hx₁ 4)
    (pow_dvd_pow_of_dvd hx₂ 7)) (pow_dvd_pow_of_dvd hx₃ 42)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,
    mul_comm (bayDisc u w t),mul_comm (w*(u-w)),mul_comm t] at hp
  exact (pow_dvd_pow _ (bay_local hμ hw' ht hloc)).trans hp

end
end
end
section
variable {K : Type} [Field K] {P R Q A D f : K[X][X]} {e d n w u : ℕ}
    {U V G : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
def boundPoint (P R : K[X][X]) (U : K[X]) (a b : K) (u : ℕ) :=
  eligible P U a b u ∧ ∃ w, ExactAt (moved a b R) w ∧ vertical_order (moved a b R) (w+1)

theorem bound_block (h : regular P u) (hr : R∣P)
    (h₀ : ExactAt R w) (hv : vertical_order R (w+1))
    (hU : ¬ «X» ∣ U) (ha : Koala29.Contact.Syl.ordinary A (u-1))
    (hc : Koala29.Contact.Syl.ordinary (C «X»*A-«X»*(C U*P)) (u+1))
    (hd : Koala29.Contact.Syl.ordinary D u) (f : K[X][X]) (e : ℕ) (hm : R ∣ blend f e A D) :
    «X» ∣ f.coeff e := by
  have hu := h.1
  rcases direct_tip h hU ha hc with hx|hx
  · refine blend_block h₀ hv hx ?_ ?_ f e hm
    · exact fun j => dvd_trans (pow_dvd_pow _ (by omega)) (hd j)
    rw [show u-1+1=u by omega]
    exact flat.mpr (ordinary_fiber hd)
  have he : R ∣ blend f e (C «X»*A-«X»*(C U*P)) (C «X»*D) := by
    apply blend_mod f e (A:=C «X»*A)
    · rw [sub_right_comm,sub_self,zero_sub]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr (C U)) «X»)
    rw [blend_mul]
    exact dvd_mul_of_dvd_right hm _
  refine blend_block h₀ hv hx ?_ ?_ f e he
  · rw [add_comm u]
    have hp : Koala29.Contact.Syl.ordinary (C «X» : K[X][X]) 1 := by
      rw [ordinary_iff,zoom,C_comp,pow_one]
    exact ordinary_mul hp hd
  rw [flat,fiber_mul]
  simp [fiber]

theorem bound_share (h : R ∣ blend f e A D)
    (hU : U≠0) (hr : boundPoint P R U a b u) (hs : R∣P)
    (ha : Koala29.Contact.Syl.ordinary (moved a b A) (u-1))
    (hc : Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*P)) (u+1))
    (hd : Koala29.Contact.Syl.ordinary (moved a b D) u) :
    «X»-C a ∣ f.coeff e := by
  obtain ⟨hr,w,hw,hw'⟩ := hr
  have hv : ¬ «X» ∣ taylor a U := by
    intro he
    have hj := (xd_taylor U a 1).mp (by rwa [pow_one])
    rw [← le_rootMultiplicity_iff hU,hr.1] at hj
    omega
  have he := map_dvd (moved a b) h
  rw [blend_shift] at he
  rw [map_mul,moved_cast] at hc
  have hu := bound_block hr.2 (map_dvd (moved a b) hs) hw hw' hv ha hc hd _ _ he
  rw [coeff_map] at hu
  have hk := (xd_taylor (f.coeff e) a 1).mp (by rw [pow_one];exact hu)
  rwa [pow_one] at hk

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ}

theorem bound_toll (he : e≠0) (hp : R.natDegree≤e) (hf : R.IsPrimitive) (hs : R∣P)
    (ha : A.natDegree≤d) (hd : D.natDegree≤d) (hn : resultant R D e d ≠ 0)
    (hg : ∀ j,(pencil R A D e d).coeff j∈cover V n)
    (hU : U≠0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) A-«X»*moved (site i) (value i) (C U * P)) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) D) (μ i)) :
    (I.filter fun i => boundPoint P R U (site i) (value i) (μ i)).card + V.natDegree ≤ n := by
  have hv : C V∣pencil R A D e d := by
    rw [C_dvd_iff_dvd_coeff]
    exact fun j => (cover_iff.mp (hg j)).1
  refine le_trans ?_ (show (resultant R D e d).natDegree ≤ n by
    rw [←pencil_coeff R A D e d]
    exact (cover_iff.mp (hg e)).2)
  have hD : D≠0 := by
    intro h
    rw [h,resultant_zero_right,zero_pow he,zero_mul] at hn
    contradiction
  obtain ⟨f,hf'⟩ := hv
  have ht := pencil_coeff R A D e d
  rw [hf',coeff_C_mul] at ht
  rw [← ht] at hn ⊢
  have hV := left_ne_zero_of_mul hn
  have h₀ := right_ne_zero_of_mul hn
  rw [natDegree_mul hV h₀,add_comm V.natDegree]
  have hb := pencil_dvd he hp ha hd hD
  rw [hf',blend_scalar] at hb
  have hc := (prim_relConst hf hV).dvd_of_dvd_mul_left hb
  apply Nat.add_le_add_right
  let J := I.filter fun i => boundPoint P R U (site i) (value i) (μ i)
  have hJ : Set.InjOn site ↑J := hi.mono (by exact_mod_cast filter_subset _ _)
  have ht' : ∑ _i∈J,(1:ℕ) ≤ (f.coeff e).natDegree := by
    apply charge_length h₀ hJ
    intro i h
    obtain ⟨hi',hr⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hz⟩ := hm i hi'
    rw [pow_one]
    exact bound_share hc hU hr hs hx (hy (lt_of_lt_of_le (by decide : 0<2) hr.1.2.1)) hz
  simpa [J] using ht'

end
section
open QuadTaylor.Singular.Fine.Arrow.Origin
section
variable {k : Type} [Field k] {P₀ : (Polynomial k)[X]} {a : k}
    {σ : Frozen k →+* Frozen k} {A B : MvPolynomial (Fin 4) k}
    {R Q : (Frozen k)[X][X]} {H G : (Frozen k)[X]} {e r d n : ℕ}
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
def Rotates (R : (Frozen k)[X][X]) :=
  ∀ a : k, ∀σ,Slides σ a → ∃ f : (Frozen k)[X], IsUnit f ∧ R.map (mapRingHom σ)=C f*R

private theorem rotate_divide {K : Type} [Field K] {R A M Q : K[X][X]}
    (hr : IsRelPrime R A) (hm : M∣A) (hq : M∣Q*R) : M∣Q :=
  (hr.symm.of_dvd_left hm).dvd_of_dvd_mul_right hq

private theorem rotate_height {K : Type} [Field K] {U : K[X]} (hu : IsUnit U) (V : K[X]) :
    (U*V).natDegree=V.natDegree := by
  rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu),natDegree_C_mul]
  exact fun hz => hu.ne_zero (by rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu),hz,map_zero])

theorem rotates_of_part (hp : fixedPlane k P₀=Q*R)
    (hn : fixedPlane k P₀≠0) (hf : (fixedPlane k P₀).IsPrimitive)
    (ha : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hd : Q∣angular k A B e) (hr : IsRelPrime R (angular k A B e)) : Rotates R := by
  intro a σ hσ
  have h₁ : Q.map (mapRingHom σ)*R.map (mapRingHom σ)=fixedPlane k P₀ := by
    rw [←Polynomial.map_mul,← hp,fixed_plane_map hσ.1]
  have h₂ := map_dvd (mapRingHom (mapRingHom σ)) hd
  change Q.map (mapRingHom σ) ∣ (angular k A B e).map (mapRingHom σ) at h₂
  rw [angular_invariant hσ ha hb] at h₂
  have h₃ : Q.map (mapRingHom σ) ∣ Q*R := by rw [←hp,←h₁];exact dvd_mul_right ..
  have h₄ := rotate_divide hr h₂ h₃
  obtain ⟨M,hM⟩ := h₄
  rw [hp] at h₁
  nth_rw 2 [hM] at h₁
  rw [mul_assoc] at h₁
  have hq : Q≠0 := by rw [hp] at hn;exact left_ne_zero_of_mul hn
  have h₅ := hq
  rw [hM] at h₅
  have hz := left_ne_zero_of_mul h₅
  have hw := right_ne_zero_of_mul h₅
  rw [mul_right_inj' hz] at h₁
  have hi := natDegree_mul hz hw
  rw [←hM,natDegree_map_eq_of_injective
    (show Function.Injective (mapRingHom σ) from Polynomial.map_injective _ σ.injective)] at hi
  have he := eq_C_of_natDegree_eq_zero (show M.natDegree=0 by omega)
  rw [he] at hM h₁
  exact ⟨_,hf _ (by rw [hp,hM];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _),h₁⟩

theorem rotating_pencil [Infinite k] (hR : Rotates R) (A : MvPolynomial (Fin 4) k)
    (h : MvPolynomial.degreeOf 2 A ≤ 1)
    (hg : G ∣ resultant R (polar k A) r d)
    (hn : H≠0) (hH : ∀ (a : k) (σ), Slides σ a → H.map σ∣H)
    (hv : G∣H^n) :
    ∃ V : (Frozen k)[X], V.natDegree=G.natDegree ∧
      ∀ j,(pencil R (polar k A) (drift k A) r d).coeff j ∈
        cover V (resultant R (polar k A) r d).natDegree := by
  have hs (a : k) : ∃ σ, Slides σ a := slide_lift a
  choose s hs using hs
  have hd (x : k) : G.map (s x) ∣ H^n := by
    have ht := map_dvd (mapRingHom (s x)) hv
    rw [map_pow] at ht
    exact ht.trans (pow_dvd_pow_of_dvd (hH x _ (hs x)) _)
  obtain ⟨V,M,hM,hm⟩ := repeated_dvd (pow_ne_zero n hn) _ hd
  obtain ⟨x,hx⟩ := hM.nonempty
  refine ⟨V,(hm x hx).2.trans (natDegree_map _),?_⟩
  apply coeff_space _ (hM.image (incl k).injective.injOn)
  rintro t ⟨a,ha,rfl⟩
  obtain ⟨f,hf,hf'⟩ := hR a _ (hs a)
  have h₀ := map_dvd (mapRingHom (s a)) hg
  rw [← resultant_map_map,hf',resultant_C_mul_left,(hs a).2,slide_affine _ _ h] at h₀
  have h₁ := natDegree_map_le (f:=s a) (p:=resultant R (polar k A) r d)
  change ((mapRingHom (s a)) _).natDegree ≤ _ at h₁
  rw [← resultant_map_map,hf',resultant_C_mul_left,(hs a).2,slide_affine _ _ h,
    rotate_height (hf.pow d)] at h₁
  have h₂ := (hf.pow d).isRelPrime_right.dvd_of_dvd_mul_left ((hm a ha).1.trans h₀)
  have hh := Submodule.smul_mem _ ((-1:Frozen k)^r) (cover_iff.mpr ⟨h₂,h₁⟩)
  rw [pencil_at]
  have hz : C (C (incl k a))*drift k A - polar k A =
      C (-1) * (polar k A-C (C (incl k a))*drift k A) := by rw [map_neg,map_one];ring
  rw [hz,resultant_C_mul_right]
  rwa [smul_eq_C_mul,map_pow,map_neg,map_one] at hh

end
section
variable {k : Type} [Field k] {P₀ : (Polynomial k)[X]} {e d n w r : ℕ} {R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {F : (Polynomial k)} {G H : (Frozen k)[X]} {A B : MvPolynomial (Fin 4) k}
open scoped Classical
variable {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
theorem hub_toll [Infinite k] (he : r≠0) (hp : R.natDegree=r)
    (hs : R∣fixedPlane k P₀) (hR : Rotates R)
    (hf : R.IsPrimitive) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hH : H≠0) (hS₀ : ∀ (a : k) (σ), Slides σ a → H.map σ∣H)
    (hw : G∣H^n) (hg : G ∣ resultant R (polar k A) r d)
    (hu : F.map (incl k)*U ≠ 0) (hi : Set.InjOn site ↑I)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    (I.filter fun i => boundPoint (fixedPlane k P₀) R (F.map (incl k)*U)
      (incl k (site i)) (incl k (value i)) (μ i)).card + G.natDegree ≤
      (resultant R (polar k A) r d).natDegree + r*U.natDegree := by
  letI : Infinite (Frozen k) := Infinite.of_injective _ (incl k).injective
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  let D := C U*polar k (nudge k A)-C (U.map σ)*polar k A
  have hd : D.natDegree≤d := by
    unfold D
    rw [← hm]
    exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  have hfree : IsRelPrime R D :=
    fun _ hx hy => hn hx (hy.trans (angular_factor hB hσ hm e))
  have hv : resultant R D r d ≠ 0 := by
    rw [← hp]
    exact Koala29.Contact.resultant_ne_of_isRelPrime (by omega) hd hfree
  have hW : (U.map σ-U).natDegree ≤ U.natDegree :=
    (natDegree_sub_le ..).trans (max_le natDegree_map_le le_rfl)
  obtain ⟨V,hv',hG⟩ := rotating_pencil hR A h hg hH hS₀ hw
  have hg' := parcel_pencil hG le_rfl hW (U:=U)
  have he' : C U*drift k A-C (U.map σ-U)*polar k A=D := by
    rw [Tensor.drift,map_sub]
    unfold D
    ring
  rw [he'] at hg'
  have hS : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((incl k).injective h)
  rw [← hv']
  apply bound_toll he hp.le hf hs ha hd hv hg' hu hS
  intro i hI
  obtain ⟨h₀,_,h₁⟩ := center_contact_pow (ht i hI)
  rw [hB] at h₁
  refine ⟨h₀,fun hx => by simpa [show μ i-1+2=μ i+1 by omega] using h₁ hx,?_⟩
  by_cases ht₀ : μ i=0
  · rw [ht₀]
    exact ordinary_zero _
  have hc := h₁ (by omega)
  rw [show μ i-1+2=μ i+1 by omega] at hc
  unfold D
  rw [← hm A]
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hc

end
section
variable {k : Type} [Field k] {P₀ : (Polynomial k)[X]} {e d n w r : ℕ} {R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {F X₀ : (Polynomial k)} {A B : MvPolynomial (Fin 4) k}
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
def stopper (P₀ : (Polynomial k)[X]) (R : (Frozen k)[X][X]) (A B : MvPolynomial (Fin 4) k) (X₀ : (Polynomial k)) (e r d : ℕ) :
    (Frozen k)[X] :=
  let P := fixedPlane k P₀
  P.leadingCoeff * resultant P P.derivative e (e-1) * X₀.map (incl k) *
    resultant R (angular k A B e) r d

theorem stopper_stable (hR : Rotates R) (ha : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (P₀ : (Polynomial k)[X]) (X₀ : (Polynomial k)) (e r d : ℕ)
    (a : k) (σ : Frozen k →+* Frozen k) (hσ : Slides σ a) :
    (stopper P₀ R A B X₀ e r d).map σ∣stopper P₀ R A B X₀ e r d := by
  have hP := fixed_plane_map hσ.1 P₀
  have hL : (mapRingHom σ) (fixedPlane k P₀).leadingCoeff=(fixedPlane k P₀).leadingCoeff := by
    rw [← leadingCoeff_map_of_injective (show Function.Injective (mapRingHom σ) from
      Polynomial.map_injective _ σ.injective),hP]
  have h₁ (D : (Frozen k)[X][X]) (n : ℕ) (hD : D.map (mapRingHom σ)=D) :
      (resultant (fixedPlane k P₀) D e n).map σ=resultant (fixedPlane k P₀) D e n := by
    change mapRingHom σ (resultant _ _ _ _) = _
    rw [← resultant_map_map,hP,hD]
  obtain ⟨f,hf,hf'⟩ := hR a _ hσ
  unfold stopper
  dsimp only
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,fixed_map hσ.1,
    h₁ _ _ (show (derivative (fixedPlane k P₀)).map (mapRingHom σ)=_ by
      rw [← derivative_map,hP])]
  rw [show ((fixedPlane k P₀).leadingCoeff).map σ=_ from hL]
  apply mul_dvd_mul_left
  change mapRingHom σ _ ∣ _
  rw [← resultant_map_map,hf',angular_invariant hσ ha hb e,resultant_C_mul_left]
  exact (mul_dvd_mul_right ((hf.pow d).dvd : f^d∣1) _).trans (by rw [one_mul])

theorem stopper_ne (he : e≠0) (hR : R.natDegree=r) (hr : r≠0) (hp : (fixedPlane k P₀).natDegree=e)
    (ha : (polar k A).natDegree≤d) (hn : IsRelPrime R (angular k A B e))
    (hd : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1) ≠ 0)
    (hx : X₀≠0) : stopper P₀ R A B X₀ e r d≠0 := by
  have hn' : resultant R (angular k A B e) r d ≠ 0 := by
    have h := Koala29.Contact.resultant_ne_of_isRelPrime
      (show 0<R.natDegree by omega) (angular_degree B e ha) hn
    rwa [hR] at h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree))) hd)
    (Polynomial.map_ne_zero hx)) hn'

theorem stopper_release {q : (Frozen k)[X]}
    (hB : polar k B=C U*fixedPlane k P₀)
    (hr : q∣resultant R (polar k A) r d)
    (hh : IsRelPrime q (stopper P₀ R A B X₀ e r d)) :
    IsCoprime (fixedPlane k P₀).leadingCoeff q ∧
    IsCoprime (resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1)) q ∧
    IsCoprime U q ∧ IsCoprime (X₀.map (incl k)) q := by
  let P := fixedPlane k P₀
  have hG := hh.symm.isCoprime
  have h : IsRelPrime q U := by
    intro f hf hu
    refine hh hf (dvd_mul_of_dvd_right ?_ _)
    apply red_dvd _ (hf.trans hr)
    rw [hB,coeff_C_mul]
    exact dvd_mul_of_dvd_left hu _
  refine ⟨hG.of_isCoprime_of_dvd_left ?_,hG.of_isCoprime_of_dvd_left ?_,
    h.symm.isCoprime,hG.of_isCoprime_of_dvd_left ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end
end
section
variable {k : Type} [Field k] {P₀ : (Polynomial k)[X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : (Polynomial k)} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
theorem protected_part [Infinite k] (N : ℕ)
    (he : e≠0) (hp : (fixedPlane k P₀).natDegree=e)
    (hpn : fixedPlane k P₀≠0) (hpr : (fixedPlane k P₀).IsPrimitive)
    (hsplit : fixedPlane k P₀=Q*R) (hrd : R.natDegree=r) (hr₀ : r≠0)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : resultant R (polar k A) r d ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1) ≠ 0)
    (hx : X₀≠0) (hF : F.map (incl k)*U ≠ 0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let «Z» := F.map (incl k)*U
    let «Y» := I.filter fun i => boundPoint P R «Z» (incl k (site i)) (incl k (value i)) (μ i)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime «Z» q ∧ IsCoprime (X₀.map (incl k)) q ∧
      «Y».card≤min q.natDegree (2*N) + r*U.natDegree := by
  have hR := rotates_of_part hsplit hpn hpr h hb hQ hn
  have hdiv : R∣fixedPlane k P₀ := by rw [hsplit];exact dvd_mul_left R Q
  have hf : R.IsPrimitive := fun f hf => hpr _ (hf.trans hdiv)
  have ho := stopper_ne he hrd hr₀ hp ha hn hk hx
  obtain ⟨G,q,hq,hH,n,hG⟩ := peel_fixed (stopper P₀ R A B X₀ e r d) hr
  have hv := hub_toll hr₀ hrd hdiv hR hf ha h hB hn ho (stopper_stable hR h hb _ _ _ _ _) hG
    (show G∣resultant R (polar k A) r d by rw [hq];exact dvd_mul_right ..) hF hi ht
  have hq' : q∣resultant R (polar k A) r d := by
    rw [hq];exact dvd_mul_left q G
  obtain ⟨hu,hw,hz,hx'⟩ := stopper_release hB hq' hH
  have hd : q∣resultant (fixedPlane k P₀) (polar k A) e d := by
    have hpn' := hpn
    rw [hsplit] at hpn'
    rw [← hp,hsplit,natDegree_mul (left_ne_zero_of_mul hpn') (right_ne_zero_of_mul hpn'),
      resultant_mul_left _ _ _ _ ha,hrd]
    exact dvd_mul_of_dvd_right hq' _
  refine ⟨q,ne_zero_of_dvd_ne_zero hr hq',hd,hu,hw,hz,hx',?_⟩
  rw [hq] at hr hv
  rw [natDegree_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)] at hv
  have ht := (Finset.card_filter_le I (fun i =>
    boundPoint (fixedPlane k P₀) R (F.map (incl k)*U) (incl k (site i)) (incl k (value i)) (μ i))).trans hs
  omega

end
section
variable {K : Type} [Field K] {P R Q A D f : K[X][X]} {e d n w u : ℕ}
    {U V G : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
theorem vertical_sharp (hq : Sharp Q w) (hv : vertical_order (Q*R) (w+u)) :
    vertical_order R u := by
  obtain ⟨J,hJ⟩ := ordinary_fiber hq.low
  have hx := hq.top
  rw [←fiber_coeff,hJ,coeff_X_pow_mul',if_pos le_rfl,tsub_self] at hx
  rw [flat,fiber_mul,hJ,mul_assoc,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hv
  rw [flat]
  exact prime_X.pow_dvd_of_dvd_mul_left _ (mt X_dvd_iff.mp hx) hv

theorem horizontal_sharp (hq : Sharp Q w) (hr : regular R n)
    (hv : «X»^2 ∣ (Q*R).coeff (w+(n-2))) :
    «X»^2 ∣ R.coeff (n-2) := by
  have hn := hr.1
  have hq₀ : ¬ «X» ∣ Q.coeff w := mt X_dvd_iff.mp hq.top
  apply prime_X.pow_dvd_of_dvd_mul_left _ hq₀
  let J := antidiagonal (w+(n-2))
  have hm : (w,n-2)∈J := mem_antidiagonal.mpr rfl
  rw [coeff_mul,←show J=antidiagonal (w+(n-2)) from rfl,
    ←add_sum_erase _ _ hm] at hv
  apply (dvd_add_left _).mp hv
  apply dvd_sum
  intro ij h
  obtain ⟨hne,hi⟩ := mem_erase.mp h
  have he : ij.1+ij.2=w+(n-2) := mem_antidiagonal.mp hi
  have hne' : ij.1≠w := by
    intro h
    exact hne (Prod.ext h (by change ij.2=n-2;omega))
  by_cases hi' : w < ij.1
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : 2≤n-1-ij.2)).trans
      (hr.2.1 ij.2)) _
  by_cases hj : n ≤ ij.2
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : 2≤w-ij.1)).trans
      (hq.low ij.1)) _
  rw [pow_two]
  exact mul_dvd_mul ((dvd_pow_self _ (by omega : w-ij.1≠0)).trans (hq.low ij.1))
    (hr.2.2.1 _ (by omega))

theorem regular_sharp (hq : Sharp Q w) (hr : regular R n) :
    regular (Q*R) (w+n) := by
  have hn := hr.1
  have he := hq.exactAt.mul (exact_regular hr)
  rw [show w+(n-1)=w+n-1 by omega] at he
  refine ⟨by omega,he.low,?_,?_,?_⟩
  · rw [flat,fiber_mul,pow_add]
    exact mul_dvd_mul (ordinary_fiber hq.low) (flat.mp hr.2.2.1)
  · simpa only [show w+n-1+1=w+n by omega] using he.high
  intro hh
  apply hr.2.2.2.2
  refine ⟨hr.2.1,vertical_sharp hq ?_,horizontal_sharp hq hr ?_⟩
  · rw [show w+(n-1+2)=w+n-1+2 by omega]
    exact hh.2.1
  rw [show w+(n-2)=w+n-1-1 by omega]
  exact hh.2.2

theorem along_sharp (hq : Sharp (moved a b Q) w) (hr : eligible R U a b (u-w)) :
    boundPoint (Q*R) R U a b u := by
  have hu := hr.2.1
  refine ⟨⟨hr.1,?_⟩,u-w-1,exact_regular hr.2,?_⟩
  · rw [map_mul]
    simpa only [show w+(u-w)=u by omega] using regular_sharp hq hr.2
  rw [show u-w-1+1=u-w by omega]
  exact hr.2.2.2.1

end
section
variable {K : Type} [Field K] {P R Q A : K[X][X]} {e d n w u p t : ℕ}
    {U F G : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 21000
def angleRate (d : ℕ) := if d=5 then 10 else 3*(d-2)
def lineRate (d u : ℕ) :=
  min (ridge (angleRate d) u) (ridge (angleRate d) (u-1)+u)

private theorem truss_table :
    ∀d : Fin 8, 5≤d.val → ∀u : Fin 9, u.val≤d.val+1 →
    ∀w : Fin 2, ∀p : Fin 6, p.val≤d.val-2 →
    lineRate d u ≤ angleRate d * max 1 (u.val-1-w.val-p.val) +
      u.val*w.val + floorDisc (d.val-2) p.val 0 := by
  decide +kernel

theorem truss_fixed (hd : 5≤d) (hd' : d≤7) (hu : u≤d+1)
    (hw : w≤1) (hp : p≤d-2) (ht : t≠0) (ho : u-1≤t+(w+p)) :
    lineRate d u ≤ angleRate d*t + u*w + floorDisc (d-2) p 0 := by
  have h := truss_table ⟨d,by omega⟩ hd ⟨u,by omega⟩ hu ⟨w,by omega⟩ ⟨p,by omega⟩ hp
  dsimp only at h
  exact h.trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _)

theorem truss_disc (hd : 5≤d) (hd' : d≤7) (hu : u≤d+1)
    (hR : R.natDegree=d-2) (hprim : R.IsPrimitive)
    (he : ((d-2:ℕ):K)≠0) (hU : U≠0)
    (hw : w≤1) (hq : Sharp (moved a b Q) w)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hv : vertical_order (moved a b (C U*(Q*R))) u) :
    («X»-C a)^(lineRate d u-(angleRate d*U.rootMultiplicity a+u*w+
      (if boundPoint (Q*R) R U a b u then 3 else 0))) ∣ polarDisc (d-2) R := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-2≠0)
  rw [hr] at he hR
  rw [←xd_taylor,hr,←polarDisc_moved a b hR he]
  rw [map_mul,moved_cast,map_mul] at hB hv
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hprim)
  rw [moved_natDegree,hR] at hp'
  have ho := ordinary_scalar hU hB
  by_cases hz : U.rootMultiplicity a=0
  · rw [hz,Nat.sub_zero] at ho
    have hR' : Koala29.Contact.Syl.ordinary (moved a b R) (u-w-1) := by
      rw [show u-w-1=u-1-w by omega]
      exact exact_cut hq.exactAt ho
    have hV' : vertical_order (moved a b R) (u-w) := by
      by_cases hl : u≤w
      · exact fun j hj => by omega
      exact vertical_sharp hq (by rw [Nat.add_sub_of_le (by omega)];exact vertical_scalar hU hv hz)
    have hx := free_disc (angleRate d) (by rw [moved_natDegree,hR] : (moved a b R).natDegree≤r+1)
      (prim_moved hprim a b) hR' hV'
    refine dvd_trans (pow_dvd_pow _ ?_) hx
    have hl : lineRate d u≤ridge (angleRate d) (u-w)+u*w := by
      interval_cases w
      · simpa [lineRate] using min_le_left (ridge (angleRate d) u) (ridge (angleRate d) (u-1)+u)
      simpa [lineRate] using min_le_right (ridge (angleRate d) u) (ridge (angleRate d) (u-1)+u)
    split_ifs with h₁ h₂ h₂
    · omega
    · omega
    · exact False.elim (h₁ (along_sharp hq ⟨hz,h₂⟩))
    omega
  have h₁ := exact_le (hq.exactAt.mul hp) ho
  have h₂ := truss_fixed hd hd' hu hw (show p≤d-2 by omega) hz (by omega)
  rw [hr,Nat.succ_eq_add_one] at h₂
  have h₃ := floor_disc (e:=r) hp.low (show vertical_order (moved a b R) 0 from fun j hj => by omega)
  exact (pow_dvd_pow _ (by omega : lineRate d u-(angleRate d*U.rootMultiplicity a+u*w+
      (if boundPoint (Q*R) R U a b u then 3 else 0)) ≤ floorDisc (r+1) p 0)).trans h₃

end
section
variable {K : Type} [Field K] {P R Q A : K[X][X]} {e d n w u p t N H x y : ℕ}
    {U F G : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 22000
theorem gate_order (hd : 5≤d) (hd' : d≤7) (hu : u≤d+1)
    (hQ : Q.natDegree=1) (hR : R.natDegree=d-2) (ha : A.natDegree≤d)
    (hp : Q.IsPrimitive) (hf : R.IsPrimitive)
    (he : ((d-2:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2)) :
    («X»-C a)^(lineRate d u-(angleRate d*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 3 else 0))) ∣
        polarDisc (d-2) R * resultant Q A 1 d := by
  obtain ⟨w,hw⟩ := sharp_linear (moved_full a b hp) (by rw [moved_natDegree,hQ])
  have hw' := hw.bound
  rw [moved_natDegree,hQ] at hw'
  have hx := truss_disc hd hd' hu hR hf he hU hw' hw hB (vertical_contact hc)
  have hy : («X»-C a)^(u*w) ∣ resultant Q A 1 d := by
    have hz := moved_resultant (R:=Q) a b ha
    rw [hQ] at hz
    rw [←xd_taylor,←hz]
    simp only [map_mul,show moved a b (C U)*(moved a b Q*moved a b R)=
        moved a b Q*(moved a b (C U)*moved a b R) by ring] at hc
    have hl : (moved a b (C U)*moved a b R).natDegree+2≤d := by
      rw [moved_cast]
      exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans (by rw [moved_natDegree,hR];omega)
    exact linear_result (by rw [moved_natDegree,hQ]) hl hw' hw.low hc
  have h := mul_dvd_mul hx hy
  rw [←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

theorem gate_total (hd : 5≤d) (hd' : d≤7)
    (hQ : Q.natDegree=1) (hR : R.natDegree=d-2) (ha : A.natDegree≤d)
    (hp : Q.IsPrimitive) (hf : R.IsPrimitive)
    (he : ((d-2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (1*N+x)) (hw' : weighted R N ((d-2)*N+y))
    (hH : d*N≤H) (hA : weighted A N H)
    (hrel : IsRelPrime Q A) (hdisc : polarDisc (d-2) R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ A (C U*(Q*R))) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,lineRate d (μ i)) ≤ (d-3)*((d-2)*N+2*y)+(H+d*x)+
      angleRate d*(∑i∈I,U.rootMultiplicity (site i))+3*J.card := by
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<Q.natDegree) ha hrel
  rw [hQ] at hr
  let s (i : ι) := angleRate d*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 3 else 0
  let f (i : ι) := lineRate d (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (polarDisc (d-2) R * resultant Q A 1 d).natDegree :=
    charge_length (mul_ne_zero hdisc hr) hi (fun i h =>
      gate_order hd hd' (hμ i h) hQ hR ha hp hf he hU (hc i h).2.1 (hc i h).2.2)
  rw [natDegree_mul hdisc hr] at hh
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  rw [hz] at hA
  have h₅ := degree_resultant hw hA
  rw [one_mul,←hz] at h₅
  have h₆ : (polarDisc (d-2) R).natDegree ≤ (d-3)*((d-2)*N+2*y) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-2≠0)
    rw [hr] at hw'
    rw [hr,show d-3=r by omega]
    exact polarDisc_height (e:=r) hw'
  have hs : ∑ i∈I,s i = angleRate d*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 3*(I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right
    (hh.trans (Nat.add_le_add h₆ h₅)) _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {P R Q A : K[X][X]} {e d n w u p t N H x y m : ℕ}
    {U F G : K[X]} {a b : K}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 22000
def relayBill (I : Finset ι) (μ : ι→ℕ) (d H N m : ℕ) :=
  (∑i∈I,lineRate d (μ i))+(angleRate d+1)*(d*N) ≤
    ((d-3)*(d-2)+d)*N+(angleRate d+1)*H+3*m

theorem relay_total (hd : 5≤d) (hd' : d≤7)
    (hQ : Q.natDegree=1) (hR : R.natDegree=d-2) (ha : A.natDegree≤d)
    (hp : Q.IsPrimitive) (hf : R.IsPrimitive)
    (he : ((d-2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N))
    (hH : d*N≤H) (hA : weighted A N H)
    (hrel : IsRelPrime Q A) (hdisc : polarDisc (d-2) R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+(d-2)*G.natDegree) :
    relayBill I μ d H N m := by
  have hq := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  have hr := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  have hb := crest_weighted_iff.mpr hB
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq hr),crest_mul hq hr] at hb
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr)
  rw [hQ] at hx
  rw [hR] at hy
  have ht := gate_total hd hd' hQ hR ha hp hf he hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hH hA hrel hdisc hi hμ hc
  dsimp only at ht
  unfold relayBill
  interval_cases d <;> norm_num [angleRate] at ht ⊢ <;> omega

theorem relay_simple (h : IsRelPrime (Q*R) (Q*R).derivative) :
    IsRelPrime R R.derivative := by
  rw [derivative_mul] at h
  intro T hT hT'
  exact h (dvd_mul_of_dvd_right hT _) (dvd_add
    (dvd_mul_of_dvd_right hT _) (dvd_mul_of_dvd_right hT' _))

end
section
variable {k : Type} [Field k] {P₀ : (Polynomial k)[X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : (Polynomial k)} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_relay [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hd : 5≤d) (hd' : d≤7) (he : e+1=d)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=1)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : d*N≤ altitude N (law A B)) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤d+1)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (incl k)) q ∧
      relayBill I μ d (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=d-2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((d-2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hfq : Q.IsPrimitive := fun f h => hf _ (h.trans h₀)
  have hq : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((incl k).injective hxy)
  have hc : gates I (fun i => incl k (site i)) (fun i => incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (incl k) (p:=F)] at hu
  exact relay_total hd hd' hqd hrd ha hfq hfr he' hU hw hH (numerator_weight A B N)
    hq hdr hi' hμ hc hu h₇

end
section
variable {K : Type} [Field K] {P R Q D : K[X][X]}
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem split_rel (hs : P=Q*R) (h : IsRelPrime P P.derivative)
    (hd : ∀ T, T ∣ P → T ∣ D → T ∣ Q) : IsRelPrime R D := by
  rw [hs,derivative_mul] at h
  intro T hr hv
  have ht : T∣P := by rw [hs];exact dvd_mul_of_dvd_right hr _
  have hq := hd T ht hv
  exact h (dvd_mul_of_dvd_left hq _) (dvd_add (dvd_mul_of_dvd_right hr _)
    (dvd_mul_of_dvd_left hq _))

theorem split_angle (h : IsRelPrime P P.derivative)
    (hd : (gcd P D).natDegree=1) :
    ∃ Q R, P=Q*R ∧ Q.natDegree=1 ∧ Q∣D ∧ IsRelPrime R D := by
  obtain ⟨R,hR⟩ := gcd_dvd_left P D
  exact ⟨_,R,hR,hd,gcd_dvd_right _ _,split_rel hR h (fun _ h₁ h₂ => dvd_gcd h₁ h₂)⟩

end
end
section
set_option synthInstance.maxSize 4096
open Polynomial Finset Koala29.Contact.Syl
variable {d u w p t : ℕ} {s : Bool}
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
def forkA (d : ℕ) := if d=5 then 8 else 5
def forkB (d : ℕ) := if d=5 then 2 else 1
def forkC (d : ℕ) := if d=5 then 3 else 1
def forkT (d : ℕ) := if d=5 then 22 else 5*(d-3)
def forkM (d : ℕ) := if d=5 then 6 else 4

def forkFee (d u : ℕ) :=
  if d=5 then [0,0,3,14,30,47,66].getD u 0
  else if d=6 then [0,0,1,6,13,23,35,46].getD u 0
  else [0,0,1,6,12,22,33,51,66].getD u 0

def forkQ (w : ℕ) (s : Bool) := floorDisc 2 w (if s then 0 else 2)

def forkExtra (d p : ℕ) :=
  if 2≤p ∧ p+2≤d-3 then min (4*forkB d) (forkB d+forkM d) else forkB d+forkM d

def forkR (d u w p t : ℕ) (s : Bool) :=
  forkB d*(floorDisc (d-3) p 0) +
    (if s=true ∧ t=0 ∧ u=w+p+1 then forkExtra d p else 0)

private theorem fork_table (s b : Bool) :
    ∀d : Fin 8, 5≤d.val → ∀u : Fin 9, u.val≤d.val+1 →
    ∀w : Fin 3, ∀p : Fin 5, p.val≤d.val-3 →
    (s=false → w.val=1) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤d.val-3) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    forkFee d u ≤ forkA d * forkQ w s + forkR d u w p t s +
      forkC d * (p.val*(u.val-w.val)) + forkT d*t := by
  cases s <;> cases b <;> decide +kernel

theorem fork_bound (hd : 5≤d) (hd' : d≤7) (hu : u≤d+1)
    (hw : w≤2) (hp : p≤d-3) (hs : s=false → w=1)
    (ht : u-1≤t+(w+p))
    (hv : s=true → t=0 → u=w+p+1 → 1≤p ∧ p+1≤d-3) :
    forkFee d u ≤ forkA d * forkQ w s + forkR d u w p t s +
      forkC d * (p*(u-w)) + forkT d*t := by
  have h (b : Bool) := fork_table s b ⟨d,by omega⟩ hd ⟨u,by omega⟩ hu ⟨w,by omega⟩ ⟨p,by omega⟩ hp hs
  dsimp only at h
  by_cases hz : t=0
  · rw [hz]
    exact h true (fun _ => by omega) (fun a _ => hv a hz)
  have h₁ := h false (by simp) (by simp)
  simp only [forkR,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {P R Q A : K[X][X]} {e d n w u p t N H x y m : ℕ}
    {U F G : K[X]} {a b : K} {s : Bool}
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
theorem fork_check (he : 2≤e+1) (hp : p≤e+1) :
    floorDisc (e+1) p 0=(p-1)*p := by
  unfold floorDisc
  split
  · have : p=0 := by omega
    simp [this]
  simp [hp]

theorem fork_ceil (he : 2≤e+1) (hp : p+1≤e+1) (hp' : 1≤p) :
    floorDisc (e+1) p (p+1)=floorDisc (e+1) p 0+1 := by
  rw [fork_check he (by omega)]
  unfold floorDisc
  rw [if_neg (by omega),if_pos (by omega),min_eq_right hp]
  omega

theorem fork_active (hp : ExactAt R p) (hv : vertical_order R (p+1))
    (hr : R.natDegree≤d-3) (hf : ¬ C «X» ∣ R) :
    1≤p ∧ p+1≤d-3 := by
  refine ⟨?_,vertical_cap hr hf hv⟩
  by_contra! h
  apply hp.high
  intro j
  by_cases hj : j=0
  · rw [hj,show p+1-0=1 by omega,pow_one]
    exact hv 0 (by omega)
  simp [show p+1-j=0 by omega]

theorem fork_heavy (hp : ExactAt R p) (hb : heavy R p)
    (hr : R.natDegree≤d-3) (hf : ¬ C «X» ∣ R) :
    2≤p ∧ p+2≤d-3 := by
  refine ⟨?_,vertical_cap hr hf hb.2.1⟩
  by_contra! hm
  apply hp.high
  intro i
  by_cases hi : i=0
  · have he := hb.2.2
    rw [show p-1=0 by omega] at he
    rw [hi]
    exact dvd_trans (pow_dvd_pow _ (by omega)) he
  by_cases hi' : i<p+1
  · rw [show p+1-i=1 by omega,pow_one]
    exact hb.2.1 i (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem fork_order_r (hd : 5≤d) (hr : R.natDegree=d-3)
    (he : ((d-3:ℕ):K)≠0) (hf : R.IsPrimitive)
    (hp : ExactAt (moved a b R) p)
    (hs : s=true → Sharp (moved a b Q) w)
    (hv : s=true → U.rootMultiplicity a=0 → u=w+p+1 →
      vertical_order (moved a b R) (p+1)) :
    («X»-C a)^(forkR d u w p (U.rootMultiplicity a) s -
      (if boundPoint (Q*R) R U a b u then forkM d else 0)) ∣
      (polarDisc (d-3) R)^(forkB d) := by
  have hr' : (moved a b R).natDegree≤d-3 := by rw [moved_natDegree,hr]
  have hf' := prim_moved hf a b
  have hh : (moved a b R).natDegree=d-3 := by rw [moved_natDegree,hr]
  obtain ⟨e,h₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-3≠0)
  rw [Nat.succ_eq_add_one] at h₀
  rw [h₀] at he hr
  rw [←xd_taylor,taylor_pow,forkR,h₀,←polarDisc_moved a b hr he]
  split
  · rename_i hj
    obtain ⟨h₁,h₂,h₃⟩ := hj
    have hV := hv h₁ h₂ h₃
    obtain ⟨h₄,h₅⟩ := fork_active hp hV hr' hf'
    by_cases hb : heavy (moved a b R) p
    · have h₆ := fork_heavy hp hb hr' hf'
      have hx := pow_dvd_pow_of_dvd (polarDisc_heavy h₆.1 (by omega : p<e) hb) (forkB d)
      rw [←pow_mul,mul_comm _ (forkB d),mul_add,mul_comm _ 4] at hx
      rw [forkExtra,if_pos h₆,fork_check (by omega) (by omega)]
      exact (pow_dvd_pow _ (by omega)).trans hx
    have hreg : regular (moved a b R) (p+1) :=
      ⟨by omega,by simpa using hp.low,hV,hp.high,by simpa using hb⟩
    have hbound : boundPoint (Q*R) R U a b u :=
      along_sharp (hs h₁) ⟨h₂,by rw [show u-w=p+1 by omega];exact hreg⟩
    have hx := pow_dvd_pow_of_dvd (floor_disc (e:=e) hp.low hV) (forkB d)
    rw [←pow_mul,mul_comm _ (forkB d),fork_ceil (by omega) (by omega) h₄,mul_add,mul_one] at hx
    rw [if_pos hbound]
    apply dvd_trans _ hx
    apply pow_dvd_pow
    unfold forkExtra
    split <;> omega
  simp only [add_zero]
  have hx := pow_dvd_pow_of_dvd (floor_disc (e:=e) hp.low
    (show vertical_order (moved a b R) 0 from fun i hi => by omega)) (forkB d)
  rw [←pow_mul,mul_comm _ (forkB d)] at hx
  exact (pow_dvd_pow _ (Nat.sub_le ..)).trans hx

end
section
variable {K : Type} [Field K] {E R Q A : K[X][X]} {e d n w u p t N H x y m : ℕ}
    {U F G : K[X]} {a b : K} {s : Bool}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem fork_order_q (hq : Q.natDegree=2) (he : ((2:ℕ):K)≠0) (hf : Q.IsPrimitive)
    (a b : K) :
    ∃ w, ∃ s : Bool, w≤2 ∧ ExactAt (moved a b Q) w ∧ (s=false → w=1) ∧
      (s=true → Sharp (moved a b Q) w) ∧ («X»-C a)^forkQ w s ∣ polarDisc 2 Q := by
  obtain ⟨w,hw,hw',h⟩ := exact_quad (moved_full a b hf) (by rw [moved_natDegree,hq])
  rcases h with h|⟨rfl,h⟩
  · refine ⟨w,true,hw,hw',by simp,fun _ => h,?_⟩
    rw [←xd_taylor,forkQ,←polarDisc_moved a b (e:=1) hq he]
    exact floor_disc hw'.low (show vertical_order (moved a b Q) 0 from fun j hj => by omega)
  refine ⟨1,false,hw,hw',fun _ => rfl,by simp,?_⟩
  rw [←xd_taylor,forkQ,←polarDisc_moved a b (e:=1) hq he]
  have hv : vertical_order (moved a b Q) 2 := by
    intro j hj
    interval_cases j
    · simpa using hw'.low 0
    exact X_dvd_iff.mpr h
  exact floor_disc hw'.low hv

def forkTest (d : ℕ) (Q R E : K[X][X]) :=
  (polarDisc 2 Q)^(forkA d)*(polarDisc (d-3) R)^(forkB d)*
    (resultant R E (d-3) (d-2))^(forkC d)

theorem fork_order (hd : 5≤d) (hd' : d≤7) (hu : u≤d+1)
    (hQ : Q.natDegree=2) (hR : R.natDegree=d-3) (hE : E.natDegree≤d-2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((d-3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hv : vertical_order (moved a b (C U*(Q*R))) u)
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(forkFee d u-(forkT d*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then forkM d else 0))) ∣ forkTest d Q R E := by
  obtain ⟨w,s,hw,hw',hs,hs',h₁⟩ := fork_order_q hQ he' hq a b
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hR] at hp'
  rw [map_mul,moved_cast,map_mul] at hB hv
  have ht := exact_le (hw'.mul hp) (ordinary_scalar hU hB)
  have hh (h : s=true) (hz : U.rootMultiplicity a=0) (hn : u=w+p+1) :
      vertical_order (moved a b R) (p+1) := by
    refine vertical_sharp (hs' h) ?_
    rw [show w+(p+1)=u by omega]
    exact vertical_scalar hU hv hz
  have h₂ := fork_order_r hd hR he hr hp hs' hh
  have h₃ : («X»-C a)^(p*(u-w)) ∣ resultant R E (d-3) (d-2) := by
    have hx := moved_resultant (R:=R) a b hE
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    rw [map_mul] at hD
    exact order_resultant hp' hp.low (exact_cut hw' hD)
  have hg (h : s=true) (hz : U.rootMultiplicity a=0) (hn : u=w+p+1) :
      1≤p ∧ p+1≤d-3 :=
    fork_active hp (hh h hz hn) (by rw [moved_natDegree,hR]) (prim_moved hr a b)
  have hfee := fork_bound hd hd' hu hw hp' hs (by omega : u-1≤U.rootMultiplicity a+(w+p)) hg
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ (forkA d)) h₂)
    (pow_dvd_pow_of_dvd h₃ (forkC d))
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (forkQ w s),mul_comm (p*(u-w))] at h₄
  exact (pow_dvd_pow _ (by omega)).trans h₄

end
end
end Aster71.Plane.Cramer.Tensor
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {E R Q A : K[X][X]} {d N H x y z m : ℕ} {U F G : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def forkHeight (d N x y z : ℕ) :=
  forkA d * (2*N+2*x) + forkB d * ((d-4)*((d-3)*N+2*y)) +
    forkC d * ((d-3)*((d-2)*N+z)+(d-2)*y)

theorem fork_total (hd : 5≤d) (hd' : d≤7)
    (hQ : Q.natDegree=2) (hR : R.natDegree=d-3) (hE : E.natDegree≤d-2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((d-3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (2*N+x)) (hw' : weighted R N ((d-3)*N+y))
    (hw'' : weighted E N ((d-2)*N+z))
    (hrel : IsRelPrime R E) (hdisc : polarDisc (d-3) R≠0) (hdisc' : polarDisc 2 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,forkFee d (μ i)) ≤ forkHeight d N x y z+
      forkT d*(∑i∈I,U.rootMultiplicity (site i))+forkM d*J.card := by
  have hv := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) hE hrel
  rw [hR] at hv
  have hn : forkTest d Q R E≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc)) (pow_ne_zero _ hv)
  let s (i : ι) := forkT d*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then forkM d else 0
  let f (i : ι) := forkFee d (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (forkTest d Q R E).natDegree :=
    charge_length hn hi (fun i h =>
      fork_order hd hd' (hμ i h) hQ hR hE hq hr he he' hU
        (hc i h).2.1 (vertical_contact (hc i h).2.2) (hm i h))
  rw [forkTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₅ := degree_resultant hw' hw''
  have h₆ : (polarDisc (d-3) R).natDegree ≤ (d-4)*((d-3)*N+2*y) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-3≠0)
    rw [hr] at hw'
    rw [hr,show d-4=r by omega]
    exact polarDisc_height (e:=r) hw'
  have h₇ : (polarDisc 2 Q).natDegree ≤ 2*N+2*x := by
    simpa only [one_mul] using polarDisc_height (e:=1) hw
  have htot : (∑i∈I,f i) ≤ forkHeight d N x y z :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₇) (Nat.mul_le_mul_left _ h₆))
      (Nat.mul_le_mul_left _ h₅))
  have hs : ∑ i∈I,s i = forkT d*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = forkM d*(I.filter fun i =>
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
def forkCost (d : ℕ) := forkT d+(d-3)*forkC d

def forkBill (I : Finset ι) (μ : ι→ℕ) (d H N m : ℕ) :=
  (∑i∈I,forkFee d (μ i))+forkCost d*(d*N) ≤
    forkHeight d N 0 0 0+forkCost d*H+forkM d*m

theorem track_total (hd : 5≤d) (hd' : d≤7)
    (hQ : Q.natDegree=2) (hR : R.natDegree=d-3)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((d-3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : d*N≤H)
    (hD : weighted (Q*E) N (H+G.natDegree))
    (hn : Q*E≠0) (hl : (Q*E).natDegree≤d)
    (hrel : IsRelPrime R E) (hdisc : polarDisc (d-3) R≠0) (hdisc' : polarDisc 2 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d+1)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+(d-3)*G.natDegree) :
    forkBill I μ d H N m := by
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
  have hw : weighted E N ((d-2)*N+(z+G.natDegree-x)) := by
    apply crest_weighted_iff.mp
    interval_cases d <;> omega
  have ht := fork_total hd hd' hQ hR (by omega : E.natDegree≤d-2)
    hq hr he he' hU (crest_weighted_iff.mp hx.le) (crest_weighted_iff.mp hy.le)
    hw hrel hdisc hdisc' hi hμ hc hm
  dsimp only at ht
  unfold forkBill
  interval_cases d <;> norm_num [forkHeight,forkA,forkB,forkCost,forkC,forkT,forkM] at ht ⊢ <;> omega

end
end
section
open QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k : Type} [Field k] {P₀ : (Polynomial k)[X]} {e d N : ℕ}
    {U : (Frozen k)[X]} {F : (Polynomial k)} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem angle_normal [Infinite k]
    (ha : (polar k A).natDegree≤d)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (e N : ℕ)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ «Z» : (Frozen k)[X][X],∃ E : (Frozen k)[X],
      «Z»*C E=angular k A B e ∧ «Z».natDegree≤d ∧
      weighted «Z» N (altitude N (law A B)+U.natDegree) ∧
      ∀ i∈I,Koala29.Contact.Syl.ordinary (moved (incl k (site i)) (incl k (value i)) «Z») (μ i) := by
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  let «Z» := C U*(polar k A).map (mapRingHom σ)-C (U.map σ)*polar k A
  refine ⟨«Z»,F.map (incl k)*(fixedPlane k P₀).coeff e,?_,?_,
    wedge_weight σ U (numerator_weight A B N),?_⟩
  · have hv : (mapRingHom σ) (F.map (incl k)*U)=F.map (incl k)*U.map σ := by
      change (F.map (incl k)*U).map σ=_
      rw [Polynomial.map_mul,fixed_map hσ]
    unfold «Z»
    rw [angular,hm A,← hm B,hB,Polynomial.map_mul,map_C,fixed_plane_map hσ,hv,
      coeff_C_mul,coeff_C_mul,map_mul,map_mul,map_mul,map_mul,map_mul]
    ring
  · exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  intro i hi
  by_cases h₀ : μ i=0
  · rw [h₀]
    exact ordinary_zero _
  have hx := (center_contact_pow (ht i hi)).2.2 (by omega)
  rw [hB,show μ i-1+2=μ i+1 by omega] at hx
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hx

theorem angle_linear [Infinite k]
    (ha : (polar k A).natDegree≤d)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hp : (fixedPlane k P₀).IsPrimitive)
    (e N : ℕ) {L : (Frozen k)[X][X]}
    (hn : angular k A B e≠0) (hl : angular k A B e=fixedPlane k P₀*L)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ M : (Frozen k)[X][X],P*M≠0 ∧ (P*M).natDegree≤d ∧
      weighted (P*M) N (altitude N (law A B)+U.natDegree) ∧
      (∀ i∈I,Koala29.Contact.Syl.ordinary (moved (incl k (site i)) (incl k (value i)) (P*M)) (μ i)) ∧
      (IsRelPrime P M → IsRelPrime P L) := by
  obtain ⟨«Z»,E,hZ,hz,hw,ho⟩ := angle_normal ha hB e N ht
  rw [← hZ] at hn hl
  obtain ⟨M,rfl,hm⟩ := strip_scale hp hl hn
  exact ⟨M,left_ne_zero_of_mul hn,hz,hw,ho,hm⟩

end
section
variable {k : Type} [Field k] {P₀ : (Polynomial k)[X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : (Polynomial k)} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem split_quantity {K : Type} [Field K] {P D : K[X][X]} {a : ℕ}
    (h : IsRelPrime P P.derivative)
    (hd : (gcd P D).natDegree=a) :
    ∃ Q R, P=Q*R ∧ Q.natDegree=a ∧ Q∣D ∧ IsRelPrime R D := by
  obtain ⟨R,hR⟩ := gcd_dvd_left P D
  exact ⟨_,R,hR,hd,gcd_dvd_right _ _,split_rel hR h (fun _ h₁ h₂ => dvd_gcd h₁ h₂)⟩

theorem extract_angle {K : Type} [Field K] {Q R «Z» D : K[X][X]} {V : K[X]}
    (hq : Q.IsPrimitive) (hr : 0<R.natDegree) (hv : «Z»*C V=D)
    (hQ : Q∣D) (hn : IsRelPrime R D) :
    ∃ E, «Z»=Q*E ∧ Q*E≠0 ∧ IsRelPrime R E := by
  have hd : D≠0 := by
    intro hz
    have hu := hn.isUnit_of_dvd (show R∣D by rw [hz];exact dvd_zero _)
    have := natDegree_eq_zero_of_isUnit hu
    omega
  rw [←hv] at hd hn hQ
  have hc := prim_relConst hq (C_ne_zero.mp (right_ne_zero_of_mul hd))
  obtain ⟨E,rfl⟩ := hc.dvd_of_dvd_mul_right hQ
  exact ⟨E,rfl,left_ne_zero_of_mul hd,hn.of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_left E Q) _)⟩

theorem protected_track [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hd : 5≤d) (hd' : d≤7) (he : e+1=d)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=2)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : d*N≤ altitude N (law A B)) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤d+1)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (incl k)) q ∧
      forkBill I μ d (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=d-3 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((d-3:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤2) hqd he₂ hks'
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((incl k).injective hxy)
  have hc : gates I (fun i => incl k (site i)) (fun i => incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (incl k) (p:=F)] at hu
  obtain ⟨«Z»,V,hz,hZ,hW,hM⟩ := angle_normal ha hB e N ht
  obtain ⟨E,rfl,hE,hrel⟩ := extract_angle hfq (by omega : 0<R.natDegree) hz hQ hn
  exact track_total hd hd' hqd hrd hfq hfr he' he₂ hU hw hH hW hE hZ hrel hdr hdq
    hi' hμ hc hM hu h₇

end
section
variable {K : Type} [Field K] {L V Q E R A : K[X][X]} {a b : K} {f : K[X]}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
theorem knot_center (hq : Q.natDegree=3) (hL : L.natDegree=1)
    (h : Q=L*V) (hf : hasseDeriv 2 Q=C f*L) :
    V.natDegree=2 ∧ f=3*V.leadingCoeff := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  rw [h] at hn
  have hV : V.natDegree=2 := by
    rw [h,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hL] at hq
    omega
  have hx := congrArg (fun P : K[X][X] => P.coeff 1) hf
  rw [hasseDeriv_coeff,show 1+2=Q.natDegree by omega,show Q.natDegree.choose 2=3 by rw [hq];decide,
    Nat.cast_ofNat,coeff_natDegree,coeff_C_mul,show L.coeff 1=L.leadingCoeff by rw [←hL,coeff_natDegree],h,leadingCoeff_mul] at hx
  exact ⟨hV,mul_right_cancel₀ (leadingCoeff_ne_zero.mpr (left_ne_zero_of_mul hn))
    (by rw [←hx];ring)⟩

theorem knot_tip (hl : L.natDegree=1) (hv : V.natDegree=2) (hV : fiber V≠0)
    (hh : (L*V).coeff 2=3*V.coeff 2*L.coeff 0)
    (he : (2:K)≠0) (ht : vertical_order (L*V) 2) :
    vertical_order (L*V) 3 ∧ Koala29.Contact.Syl.ordinary L 1 := by
  have h₀ := ht 0 Dp
  have h₁ := ht 1 Dp
  have hx := eq_X_add_C_of_natDegree_le_one hl.le
  have hf (n : ℕ) : (L*V).coeff (n+1)=L.coeff 1*V.coeff n+L.coeff 0*V.coeff (n+1) := by
    conv_lhs => rw [hx]
    rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul]
  rw [coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero] at h₀
  rw [hf 0] at h₁
  have hL : «X»∣L.coeff 0 := by
    by_contra hn
    have hv₀ := (prime_X.dvd_or_dvd h₀).resolve_left hn
    have hv₁ := (prime_X.dvd_or_dvd ((dvd_add_right
      (dvd_mul_of_dvd_right hv₀ (L.coeff 1))).mp h₁)).resolve_left hn
    have hm : 2*(L.coeff 0*V.coeff 2)=L.coeff 1*V.coeff 1 := by
      rw [hf 1] at hh
      exact add_right_cancel (b:=L.coeff 0*V.coeff 2) (by rw [hh]; ring)
    have ht' : ¬(«X»:K[X])∣2 := by simpa [X_dvd_iff] using he
    have hv₂ := (prime_X.dvd_or_dvd ((prime_X.dvd_or_dvd
      (show «X»∣2*(L.coeff 0*V.coeff 2) by rw [hm];exact dvd_mul_of_dvd_right hv₁ _)).resolve_left ht')).resolve_left hn
    apply hV
    ext i
    rw [fiber_coeff,coeff_zero]
    by_cases hi : i≤2
    · interval_cases i <;> rw [←X_dvd_iff] <;> assumption
    rw [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < i),coeff_zero]
  constructor
  · intro j hj
    by_cases h : j<2
    · exact ht j h
    rw [show j=2 by omega,hh]
    exact dvd_mul_of_dvd_right hL _
  intro j
  by_cases h : j=0
  · simpa [h] using hL
  simp [show 1-j=0 by omega]

theorem knot_moved (hq : Q.natDegree=3) (hp : Q.IsPrimitive) (hL : L.natDegree=1)
    (h : Q=L*V) (hf : hasseDeriv 2 Q=C f*L) (he : (2:K)≠0)
    (ht : vertical_order (moved a b Q) 2) :
    vertical_order (moved a b Q) 3 ∧ Koala29.Contact.Syl.ordinary (moved a b L) 1 := by
  obtain ⟨hv,hf'⟩ := knot_center hq hL h hf
  have hV : V.IsPrimitive := fun f hf => hp _ (hf.trans (by rw [h];exact dvd_mul_left ..))
  have hh : (moved a b Q).coeff 2 =
      3*(moved a b V).coeff 2*(moved a b L).coeff 0 := by
    have hC : (moved a b (hasseDeriv 2 Q)).coeff 0=(moved a b Q).coeff 2 := by
      rw [moved_def,moved_def,taylor_coeff_zero,←hasseDeriv_map,←taylor_coeff]
    rw [←hC,hf,map_mul,moved_cast,coeff_C_mul,hf',taylor_mul,top_shift hv]
    rw [←C_ofNat (R:=K) 3,taylor_C]
  rw [h,map_mul] at hh ht ⊢
  exact knot_tip (by rw [moved_natDegree,hL]) (by rw [moved_natDegree,hv])
    (moved_full a b hV) hh he ht

end
end
section
set_option synthInstance.maxSize 4096
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {L V Q E R A : K[X][X]} {a b : K} {f U : K[X]}
  {w p k u t : ℕ} {j : Bool}
set_option maxHeartbeats 1900000
set_option maxRecDepth 21000
def twineFee (j : Bool) (u : ℕ) :=
  if j then [0,0,3,9,17,27,38].getD u 0 else [0,0,1,7,17,27,42].getD u 0
def twineB (j : Bool) := if j then 3 else 5
def twineT (j : Bool) := if j then 11 else 15
abbrev twineHigh (j : Bool) (k : ℕ) := k=3 ∨ (j=true ∧ k=2)
def twineV (j : Bool) (k : ℕ) := if twineHigh j k then 3 else k
def twineW (j : Bool) (u w k : ℕ) := if twineHigh j k then (if j then u else w) else 0

private theorem twine_table (j b : Bool) :
    ∀u : Fin 7, ∀w : Fin 4, ∀p : Fin 2, ∀k : Fin 4, w.val≤k.val →
    (w.val=0 → k.val=0) → (b=true → u.val≤w.val+p.val+1 ∧ u.val≤p.val+k.val) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    twineFee j u ≤ floorDisc 3 w (twineV j k) + twineB j*(p.val*(u.val-w.val)) +
      2*twineW j u w k + twineT j*t := by
  cases j <;> cases b <;> decide +kernel

theorem twine_bound (j : Bool) (hu : u≤6) (hw : w≤3) (hp : p≤1)
    (hk : k≤3) (hm : w≤k) (hz : w=0 → k=0) (ht : u-1≤t+(w+p))
    (hv : t=0 → u≤p+k) :
    twineFee j u ≤ floorDisc 3 w (twineV j k) + twineB j*(p*(u-w)) +
      2*twineW j u w k + twineT j*t := by
  have h (b : Bool) := twine_table j b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ ⟨k,by omega⟩ hm hz
  dsimp only at h
  by_cases he : t=0
  · rw [he]
    exact h true (fun _ => ⟨by omega,hv he⟩)
  exact (h false (by simp)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simp;omega)) _)

theorem twine_place (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive) (hU : U≠0)
    (hw : ExactAt (moved a b Q) w) (hp : ExactAt (moved a b R) p)
    (hv : vertical_order (moved a b (C U*(Q*R))) u) :
    ∃ k, k≤3 ∧ w≤k ∧ (w=0 → k=0) ∧ (U.rootMultiplicity a=0 → u≤p+k) ∧
      vertical_order (moved a b Q) k := by
  let k := max w (if U.rootMultiplicity a=0 then u-p else 0)
  have hk : vertical_order (moved a b Q) k := by
    by_cases hz : U.rootMultiplicity a=0
    · rw [map_mul,moved_cast,map_mul,mul_comm (moved a b Q)] at hv
      have hx := vertical_linear (by rw [moved_natDegree,hR]) (moved_full a b hr) hp (vertical_scalar hU hv hz)
      unfold k
      rw [if_pos hz]
      intro i hi
      rcases lt_max_iff.mp hi with he|he
      · exact (flat.mpr (ordinary_fiber hw.low)) i he
      exact hx i he
    simpa [k,hz] using flat.mpr (ordinary_fiber hw.low)
  refine ⟨k,vertical_cap (by rw [moved_natDegree,hQ]) (prim_moved hq a b) hk,le_max_left ..,?_,?_,hk⟩
  · intro hz
    by_contra! hn
    apply hw.high
    intro i
    by_cases hii : i=0
    · rw [hii,hz,Nat.sub_zero,pow_one]
      exact hk 0 (by omega)
    simp [show w+1-i=0 by omega]
  intro hz
  unfold k
  rw [if_pos hz]
  omega

end
section
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {L V Q E R A : K[X][X]} {a b : K} {f U : K[X]}
  {w p k u t : ℕ} {j : Bool}
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
def twineRes (j : Bool) (L Q A : K[X][X]) :=
  if j then resultant L A 1 5 else resultant L Q 1 3

def twineMode (j : Bool) (L Q : K[X][X]) :=
  if j then ∃ V : K[X][X], ∃ f : K[X], Q=L*V ∧ hasseDeriv 2 Q=C f*L
  else L=hasseDeriv 2 Q

theorem twine_meet (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=1)
    (ha : A.natDegree≤5) (hq : Q.IsPrimitive)
    (he : (2:K)≠0) (hw : ExactAt (moved a b Q) w)
    (hmode : twineMode j L Q)
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hk : vertical_order (moved a b Q) k) :
    vertical_order (moved a b Q) (twineV j k) ∧
    («X»-C a)^twineW j u w k ∣ twineRes j L Q A := by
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
      rw [twineRes,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,←xd_taylor,←hx]
      exact hz
    have h₀ : 2≤k := by unfold twineHigh at h;omega
    obtain ⟨V,f,hv,hf⟩ := (show ∃ V : K[X][X], ∃ f : K[X], Q=L*V ∧ hasseDeriv 2 Q=C f*L from hmode)
    obtain ⟨h₁,h₂⟩ := knot_moved hQ hq hL hv hf he
      (show vertical_order (moved a b Q) 2 from fun i hi => hk i (by omega))
    refine ⟨h₁,?_⟩
    have h₃ := (knot_center hQ hL hv hf).1
    have hx := moved_resultant (R:=L) a b ha
    rw [hL] at hx
    rw [twineRes,if_pos rfl,if_pos rfl,←xd_taylor,←hx]
    rw [hv,map_mul,map_mul,map_mul,moved_cast,show
      C (taylor a U)*(moved a b L*moved a b V*moved a b R)=
      moved a b L*(C (taylor a U)*(moved a b V*moved a b R)) by ring] at hc
    have h₄ : (C (taylor a U)*(moved a b V*moved a b R)).natDegree+2≤5 := by
      exact (Nat.add_le_add_right ((natDegree_C_mul_le ..).trans natDegree_mul_le) _).trans
        (by rw [moved_natDegree,moved_natDegree,h₃,hR])
    have hz := linear_result (by rw [moved_natDegree,hL]) h₄ (show 1≤1 by decide) h₂ hc
    rwa [mul_one] at hz
  rw [twineV,twineW,if_neg h,if_neg h,pow_zero]
  exact ⟨hk,one_dvd _⟩

def twineTest (j : Bool) (L Q R E A : K[X][X]) :=
  polarDisc 3 Q*(resultant R E 1 2)^(twineB j)*(twineRes j L Q A)^2

theorem twine_order (hu : u≤6)
    (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=1)
    (ha : A.natDegree≤5) (hE : E.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : U≠0)
    (hmode : twineMode j L Q)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(twineFee j u-twineT j*U.rootMultiplicity a) ∣
      twineTest j L Q R E A := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨k,hk,hk',hz,hv,hk₁⟩ := twine_place hQ hR hq hr hU hw hp (vertical_contact hc)
  obtain ⟨h₀,h₃⟩ := twine_meet hQ hL hR ha hq he' hw hmode hc hk₁
  rw [map_mul,moved_cast,map_mul] at hB
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (twineV j k)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low h₀
  have h₂ : («X»-C a)^(p*(u-w)) ∣ resultant R E 1 2 := by
    have hx := moved_resultant (R:=R) a b hE
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    rw [map_mul] at hD
    exact order_resultant hp' hp.low (exact_cut hw hD)
  have hfee := twine_bound j hu hw' hp' hk hk' hz (by omega) hv
  have h₄ := mul_dvd_mul (mul_dvd_mul h₁ (pow_dvd_pow_of_dvd h₂ (twineB j)))
    (pow_dvd_pow_of_dvd h₃ 2)
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (p*(u-w)),mul_comm (twineW j u w k)] at h₄
  exact (pow_dvd_pow _ (by omega)).trans h₄

end
end Aster71.Plane.Cramer.Tensor
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {L V Q E R A : K[X][X]} {a b : K} {f U : K[X]}
  {w p k u t x y z N H : ℕ} {j : Bool}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
def twineCap (j : Bool) (N H x : ℕ) := if j then H+5*x else 3*N+4*x

theorem twine_choice (hQ : Q.natDegree=3) (ha : A.natDegree≤5)
    (he : ((3:ℕ):K)≠0) (hrel : IsRelPrime Q A)
    (hqw : weighted Q N (3*N+x)) (hw : weighted A N H) (hH : 5*N≤H) :
    ∃ j L, L.natDegree=1 ∧ twineMode j L Q ∧ twineRes j L Q A≠0 ∧
      (twineRes j L Q A).natDegree≤twineCap j N H x := by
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
    refine ⟨true,T.primPart,hL,hmode,h₁,?_⟩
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
  refine ⟨false,T,hT,rfl,?_,?_⟩
  · change resultant T Q 1 3≠0
    nth_rw 1 [eq_C_content_mul_primPart T]
    rw [resultant_C_mul_left]
    exact mul_ne_zero (pow_ne_zero _ (mt content_eq_zero_iff.mp h₀)) h₁
  change (resultant T Q 1 3).natDegree≤3*N+4*x
  have hh := degree_resultant htw hqw
  omega

theorem twine_total (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=1)
    (ha : A.natDegree≤5) (hE : E.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N (1*N+y))
    (hw'' : weighted E N (2*N+z))
    (hrel : IsRelPrime R E) (hdisc : polarDisc 3 Q≠0)
    (hmode : twineMode j L Q) (h₀ : twineRes j L Q A≠0)
    (h₁ : (twineRes j L Q A).natDegree ≤ twineCap j N H x)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i)) :
    (∑i∈I,twineFee j (μ i)) ≤ 2*(3*N+2*x)+twineB j*(2*N+z+2*y)+
      2*twineCap j N H x+twineT j*(∑i∈I,U.rootMultiplicity (site i)) := by
  have hv := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) hE hrel
  rw [hR] at hv
  have hn : twineTest j L Q R E A≠0 :=
    mul_ne_zero (mul_ne_zero hdisc (pow_ne_zero _ hv)) (pow_ne_zero _ h₀)
  let s (i : ι) := twineT j*U.rootMultiplicity (site i)
  let f (i : ι) := twineFee j (μ i) - s i
  have hh : (∑i∈I,f i) ≤ (twineTest j L Q R E A).natDegree :=
    charge_length hn hi (fun i h =>
      twine_order (hμ i h) hQ hL hR ha hE hq hr he he' hU hmode
        (hc i h).2.1 (hc i h).2.2 (hm i h))
  rw [twineTest,natDegree_mul (mul_ne_zero hdisc (pow_ne_zero _ hv)) (pow_ne_zero _ h₀),
    natDegree_mul hdisc (pow_ne_zero _ hv),natDegree_pow,natDegree_pow] at hh
  have h₅ := degree_resultant hw' hw''
  rw [one_mul] at h₅
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have htot := hh.trans (Nat.add_le_add (Nat.add_le_add h₆ (Nat.mul_le_mul_left _ h₅))
    (Nat.mul_le_mul_left _ h₁))
  rw [mul_sum]
  refine le_trans ?_ (Nat.add_le_add_right htot _)
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f s;omega

end Aster71.Plane.Cramer.Tensor
end
