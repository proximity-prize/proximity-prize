import ProximityPrize.SubmissionLower.Primary7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount7101
open Filtration.Third7101
open Power7101 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}

namespace Canvas7101
variable {d n H B l b e C D : ℕ} {U₀ : Finset K}
structure Bounded (g : Decoders) (t : Finset K) (f : Forms) : Prop where
  ne : f ≠ 0
  box : cap 35 89 f
  on : vanishes71 (strand 3 g '' (t:Set K)) f
theorem Bounded.power (hf : Bounded g t f)
    (hH : (k+1)*35 ≤ 3300) (hB : (k+1)*89 ≤ 8082) :
    cap 3300 8082 (f^(k+1)) ∧ ∀ z ∈ pts g t, f^(k+1) ∈ thick z (k+1) := by
  refine ⟨⟨(hf.box.1.pow _).mono (by nlinarith),(hf.box.2.pow _).mono (by nlinarith)⟩,?_⟩
  intro z hz
  have hx := thick_one.mpr (hf.on _ hz)
  rw [thick_eq_pow,pow_one] at hx
  rw [thick_eq_pow]
  exact Ideal.pow_mem_pow hx _
theorem common_factor {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (a b : R) : ∃ p : R, p ∣ a ∧ p ∣ b ∧ ∀ x, x ∣ a → x ∣ b → x ∣ p := by
  letI : NormalizedGCDMonoid R := Classical.arbitrary _
  exact ⟨GCDMonoid.gcd a b, gcd_dvd_left _ _, gcd_dvd_right _ _, fun _ h k => dvd_gcd h k⟩
theorem Bounded.block (hf : Bounded g t f)
    (hH : (k+1)*35 ≤ 3300) (hB : (k+1)*89 ≤ 8082)
    (hh : Slab7101.Block k (pts g t) h) (ho : Maximal g t k h) :
    ∃ p, Slab7101.Block k (pts g t) p ∧ Maximal g t k p ∧ p ∣ f := by
  obtain ⟨hc,hv⟩ := hf.power hH hB
  obtain ⟨p,ha,hb,hg⟩ := common_factor h f
  refine ⟨p,⟨ne_zero_of_dvd_ne_zero hh.1 ha,?_⟩,?_,hb⟩
  · intro j hj q hq hz
    exact (pow_dvd_pow_of_dvd ha _).trans (hh.2 j hj q hq hz)
  intro v hpr hcom
  exact hg _ (ho v hpr hcom) (hpr.dvd_of_dvd_pow (hcom _ hc hv))
theorem delta_jet (hg : Glen7101 r g t a) (hd : a ≤ 131072) :
    ∃ f, Bounded g t f := by
  obtain ⟨f,hf,hfc,hfv⟩ := hg.toSprig7101.short_jet71 hd hg.full
  exact ⟨f,hf,hfc,hfv⟩
theorem Bounded.slice (hf : Bounded g t f) (hp : h ∣ f)
    (hw : w ≤ weightedTotalDegree Fin.val h) (hd : d ≤ h.totalDegree) :
    ∃ p : Forms, p ≠ 0 ∧ cap (35-w) (89-d) p ∧
      ∀ z ∈ missed g t h, eval (strand 3 g z) p = 0 := by
  obtain ⟨p,hp⟩ := hp
  have hn : h*p ≠ 0 := hp ▸ hf.ne
  have hl := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  refine ⟨p,hr,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := hf.box
    rw [hp,←Loom.cap_equiv,Loom.weight_mul _ hl hr] at h₁ h₂
    have := hd.trans (degree_le (Loom.highest _ _))
    exact ⟨Loom.cap_equiv.mp (by omega),Loom.cap_equiv.mp (by omega)⟩
  intro z hz
  have he := hf.on _ ⟨z,(mem_filter.mp hz).1,rfl⟩
  rw [hp,map_mul,aeval_eq_eval] at he
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
end Canvas7101
namespace MereCount7101
variable {n H B l b e C D : ℕ} {U₀ : Finset K} {q : Forms}
def loose (n : ℕ) (hn : 27≤n) (hu : n≤300) : MereRidge7101.Scale 3 :=
  ⟨1,5,n-1,n+2,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
theorem productLoose (hn : 27≤n) (hu : n≤300) :
    ∏ i, (loose n hn hu).wt i = 1056 := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  rfl
theorem tight (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : cap C D f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hw : D + 5*C ≤ n) (hn : 27≤n) (hu : n≤300)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power7101.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 227800*(n+2)*(227800*(n+2))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (MereRidge7101.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hdeg := (support_degree hsub).trans (degree_le hfc.1)
  have hwt : WeightCap Fin.val C p := fun i hi => hfc.2 i (hsub hi)
  by_cases hj : p.vars.Nonempty
  · let W := loose n hn hu
    have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
      rw [productLoose]; exact hx
    obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
    rw [card_image_of_injOn ((hg.toSprig7101.strand_inj 3).mono
      (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
    rw [←hcard] at hsize
    obtain ⟨P,⟨hi⟩⟩ := UpperSelect7101.choose hb he
      (by change 0 < 227800*(n+2);omega : 0 < W.budget) T hsize
    by_cases hlarge : 3 ≤ dim P
    · exact MereAux7101.upper (W:=W) (l:=l) (b:=b) (h:=h) hT ht hi hlarge hq hc hv
        (by change 1*B+5*H<_ ;omega) he hb (by change 1*8082+5*3300<_ ;omega) ho hout
    rw [show UpperSelect7101.expense b W.budget e (dim P) = W.budget by
      unfold UpperSelect7101.expense;split_ifs <;> omega] at hi
    have hproj : ∀ x ∈ T, ∃ z ∈ u, project W.wt c x = MereRidge7101.atJet g z := by
      intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x hx)
      exact ⟨z,hz,he.symm⟩
    let V : MereRidge7101.Cloud W g u := ⟨c,T,P,hi,hproj⟩
    let i := p.vars.max' hj
    have hc' : W.base*D + W.rise*C ≤ W.wt i + W.slack := by
      change 1*D+5*C ≤ 1+i.val*5+(n-1)
      omega
    exact MereRidge7101.glen_top_cut71 hg hs hd V (i:=i)
      (weight_cap hdeg hwt hc') (fun j hj => show j ≤ i from le_max' _ _ hj)
      (by change 2*(n-1)+5≤2*(n+2);omega) hv' (max'_mem _ hj)
  have he' : p = MvPolynomial.C (p.coeff 0) :=
    vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hj)
  have hu' : 0 < u.card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hu'
  have hc' := hv' z hz
  rw [he',eval_C] at hc'
  exact hne (by rw [he',hc',map_zero])
end MereCount7101
namespace Glen7101
theorem fits (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) :
    Rest7101.Glen.Fits r (pts g t) := hg.toSprig7101.sample71 hd hm
theorem block (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hs : u ⊆ t) (k : ℕ) (hk : k≤165) :
    ∃ h, Slab7101.Block k (pts g u) h ∧ Maximal g u k h := by
  obtain ⟨p,hp,hc,hv⟩ := hg.toSprig7101.deep_jet hd hg.full
  apply Slab7101.maximal (show k≤1800 by omega) hp hc
  rintro _ ⟨z,hz,rfl⟩
  exact thick_anti _ (by omega : k+1 ≤ 166) (hv _ ⟨z,hs hz,rfl⟩)
end Glen7101
end Koala73.Slices.Orbit
end
