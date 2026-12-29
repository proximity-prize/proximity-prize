import ProximityPrize.SubmissionLower.PricePages7114
import ProximityPrize.SubmissionLower.SexticEstimate
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Multi Iris71.Geo Iris71.Geo.Radial Iris71.Geo.Radial.Sextic
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Koala73.Geometry MvPolynomial Module Finset
open scoped Classical
variable {A B h i D₀ W₀ H₀ τ C₀ C₁ : ℕ} {U : Submodule L Source2} {R₀ : ℤ}
variable {g : Decoders} {w : K} {t : Finset K}
set_option maxHeartbeats 250000 in
private lemma coordinate_bound_six {F : R} {e : Vector5} (ha : 0 < A) (hb : 0 < B)
    (hc : e ∈ box slots D₀ W₀ ![A-1,B-1]) :
    Sextic.allowed (Sextic.tray F A B D₀ W₀) 0 0 e := by
  have ha' : e 3 ≤ A-1 := hc.2.2 0
  have hb' : e 4 ≤ B-1 := hc.2.2 1
  exact ⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
    lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩

set_option maxHeartbeats 250000 in
theorem bundle_box_six (F : R) (ha : 0 < A) (hb : 0 < B) :
    bundle g w t A B D₀ W₀ τ C₀ C₁ i ≤ Sextic.bin (Sextic.tray F A B D₀ W₀) 0 0 := by
  apply le_trans (mixedSections_le D₀ W₀ slots ![A-1,B-1] (marks5 g w t) (jetWeights τ C₀ C₁) (i+1))
  apply restrictSupport_mono
  intro e he
  exact coordinate_bound_six (F:=F) ha hb he

end Atlas71.Physical.Mixed
end
end



section
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j k τ t c cut p M m n R₀ d e : ℕ} {μ : ℚ} {q : Tray}

/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def PriceAt (μ : ℚ) (d e m M : ℕ) (pay : ℚ) : Prop :=
  ∃ u s : ℚ, 0 ≤ u ∧ u < 1 ∧ μ*((1-s^2)*d) ≤ u*m ∧
    JetVolume7111.Enhanced d e m s (cost u) M u ∧ ticket d e s ≤ pay

structure Table (q : Tray) (i τ c cut p M R₀ : ℕ) (μ : ℚ) (b : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ b j m
  price : ∀ j k m : ℕ, j ≤ k → k ≤ limit q i → c*(k-j) < τ*(m+1) →
    let r := q.sizes i k j
    r 1 < p ∧ PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m < R₀ then b j m else 0)

lemma pricing_time (hc : 0 < c) (hu : 0 < τ) (hx : start i τ t cut ≤ n)
    (hj : j ≤ min (limit q i) ((n-start i τ t cut)/c)) :
    let k := min (limit q i) ((n-start i τ t cut)/c)
    let m := (n-(start i τ t cut+c*j))/τ
    start i τ t cut+c*j+τ*m ≤ n ∧ n < start i τ t cut+c*j+τ*(m+1) ∧
      c*(k-j) < τ*(m+1) ∧ t*i+c*j+τ*(cut+m+1-1) < n+1 := by
  intro k m
  have hk : c*k ≤ n-start i τ t cut := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).mp (min_le_right _ _)
  have hj' : c*j ≤ c*k := Nat.mul_le_mul_left _ hj
  have hm : τ*m ≤ n-(start i τ t cut+c*j) := Nat.mul_div_le _ _
  have hm' : n-(start i τ t cut+c*j) < τ*(m+1) := by
    rw [mul_comm τ (m+1)]; exact (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
  rw [Nat.mul_sub,Nat.add_sub_cancel,Nat.mul_add τ cut m]
  unfold start at *
  omega

theorem Table.pricing {b : ℕ → ℕ → ℚ} (tab : Table q i τ c cut p7000 M R₀ μ b)
    (hc : 0 < c) (hu : 0 < τ) (hw : q.capW < p7000) (t : ℕ) :
    Pricing q i τ t c cut p7000 M R₀ μ b := by
  refine ⟨tab.nonneg,?_⟩
  intro n hn
  let k := min (limit q i) ((n-start i τ t cut)/c)
  let m := fun j => (n-(start i τ t cut+c*j))/τ
  have hk : k ≤ limit q i := min_le_left _ _
  have hh (j : ℕ) (hj : j ≤ k) := pricing_time (q:=q) hc hu hn hj
  have hp (j : ℕ) (hj : j ≤ k) := tab.price j k (m j) hj hk (hh j hj).2.2.1
  have hprice (j : ℕ) (hj : j ≤ k) := (hp j hj).2
  unfold PriceAt at hprice
  choose! u s hs using hprice
  have hkd : k ≤ q.depth i := hk.trans (min_le_left _ _)
  have hkw : 2*k ≤ q.room i := by unfold limit at hk;omega
  let row : Row q i τ t c (n+1) p7000 M μ :=
    ⟨k,fun j => cut+m j+1,u,s,hkd,hkw,fun j hj => factorial_ne
      (by unfold Tray.room at hkw;omega),fun j hj => (hh j hj).2.2.2,
      fun j hj => (hp j hj).1,fun _ _ => Nat.succ_pos _,fun j hj => (hs j hj).1,
      fun j hj => (hs j hj).2.1,fun j hj => (hs j hj).2.2.1,fun j hj => (hs j hj).2.2.2.1⟩
  refine ⟨row,rfl,?_⟩
  unfold Row.pay charge residual
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
    (fun j hj _ => course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (hs j hj').2.2.2.2.trans ?_
  have hn' := tab.nonneg j (hj'.trans hk)
  split
  next h => exact course_le hn' h (hh j hj').1 (hh j hj').2.1
  exact course_nn hn' _ _ _
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {μ μ' u s v z x y : ℚ} {D E M d e m n p : ℕ}

/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma continue_cut {a b L m n : ℚ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hm : 0 < m)
    (hmn : m ≤ n) (hc : a + m*b < L*m^2) : a+n*b < L*n^2 := by
  have hb : b < L*m := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [ha,hc]
  have ht := mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
  have hn := mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
  linarith only [ht,hn,hc]

structure Voucher (μ : ℚ) (D E m M : ℕ) (v u s z : ℚ) : Prop where
  positive : 0 < m
  lo : 0 ≤ s
  hi : s ≤ 1
  start : 0 ≤ u
  stop : u < 1
  cost_le : cost u ≤ z
  small : μ*((1-s^2)*D) ≤ u*m
  test : ((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E) < (M:ℚ)*(m:ℚ)^2 ∨
    (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E) < (M:ℚ)*(m:ℚ)^2) ∨
    (u ≤ 17/250 ∧ 0 < s ∧
      (D:ℚ)*E*JetVolume7111.Third.factor s+3*m*((D:ℚ)+E) < (M:ℚ)*(m:ℚ)^2)
  pay : ticket D E s ≤ v

lemma Voucher.apply (a : Voucher μ D E m M v u s z) (hn : m ≤ n) (hd : d ≤ D) (he : e ≤ E)
    (h0 : 0 ≤ μ') (hμ : μ' ≤ μ) : PriceAt μ' d e n M v := by
  have hμ₀ := h0.trans hμ
  have hx := a.lo
  have hy := a.hi
  have hu := a.start
  have hw : 0 ≤ 1-s := sub_nonneg.mpr hy
  have hw' : 0 ≤ 1-s^2 := by nlinarith
  have hz : 0 ≤ cost u := le_trans (by norm_num : (0:ℚ) ≤ 89/10) (le_max_left _ _)
  have hz' := hz.trans a.cost_le
  have hn' : (m:ℚ) ≤ n := Nat.cast_le.mpr hn
  have hd' : (d:ℚ) ≤ D := Nat.cast_le.mpr hd
  have he' : (e:ℚ) ≤ E := Nat.cast_le.mpr he
  refine ⟨u,s,hu,a.stop,?_,?_,?_⟩
  · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
    gcongr
  · have := a.cost_le
    rcases a.test with (old|sharp)|⟨hsmall,hpos,cut⟩
    · left
      left
      refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
        (Nat.cast_pos.mpr a.positive) hn' old)
      gcongr
    · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
      rw [mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at sharp
      rw [mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
      refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
        (Nat.cast_pos.mpr a.positive) hn' sharp)
      gcongr
    · refine Or.inr ⟨hsmall,hpos,hy,?_⟩
      have hf : 0 ≤ JetVolume7111.Third.factor s := mul_nonneg hw (by nlinarith [sq_nonneg s])
      rw [mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
      rw [mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
      refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
        (Nat.cast_pos.mpr a.positive) hn' cut)
      gcongr
  · apply le_trans _ a.pay
    unfold ticket
    split
    · exact le_rfl
    gcongr
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {D T m M p h l q K : ℕ}

def rate (p h : ℕ) : ℚ := ((9950+quoteHeight71 h:ℚ)*1000)/(129*p)
def units (D T l : ℕ) : ℕ :=
  if l = 0 then 0 else D*T*l*l+(T+1)*1024^2

/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure Stamp (D T m M p h l q K : ℕ) : Prop where
  positive : 0 < m
  power : D < p
  angle : l ≤ 1024
  distance : q < 10000
  floor : 8900 ≤ K
  ceil : 10000*(4000*10000+4001*(10000-q)) ≤ K*(10000-q)^2
  small : (9950+quoteHeight71 h)*1000*D*(1024^2-l^2)*10000 ≤ q*129*p*m*1024^2
  test : (D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2 < M*m*m*1000*1024^2 ∨
    D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2 < M*m*m*1000*1024^2) ∨
    (q ≤ 680 ∧ 0 < l ∧
      D*T*(1024-l)*(8900*1024^2+1000*l^2)+3*((T+1)*m*1000*1024^2)*1024 <
        M*m*m*1000*1024^2*1024+D*T*(1024-l)*(5200*l*1024))

lemma Stamp.cost_le (a : Stamp D T m M p h l q K) :
    cost (q/10000) ≤ (K:ℚ)/1000 := by
  have hd : (q:ℚ) < 10000 := by exact_mod_cast a.distance
  have hf : (8900:ℚ) ≤ K := by exact_mod_cast a.floor
  have hc := Nat.cast_le (α:=ℚ) |>.mpr a.ceil
  push_cast [Nat.cast_sub a.distance.le] at hc
  have hh : 0 < 1-(q:ℚ)/10000 := by linarith
  unfold cost
  refine max_le (by linarith) ?_
  field_simp
  linarith only [hc]

lemma Stamp.smallness (a : Stamp D T m M p h l q K) :
    rate p h * ((1-((l:ℚ)/1024)^2)*D) ≤ (q:ℚ)/10000*m := by
  have hp := Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
  have hh := Nat.cast_le (α:=ℚ) |>.mpr a.small
  have hs : l^2 ≤ 1048576 := Nat.pow_le_pow_left a.angle 2
  push_cast [Nat.cast_sub hs] at hh
  unfold rate
  field_simp
  linarith only [hh]

lemma Stamp.voucher (a : Stamp D T m M p h l q K) :
    Voucher (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000) := by
  have hd : (q:ℚ) < 10000 := by exact_mod_cast a.distance
  have hD : (D:ℚ)+1 ≤ p := by exact_mod_cast a.power
  have hl : (l:ℚ) ≤ 1024 := by exact_mod_cast a.angle
  refine ⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.cost_le,a.smallness,?_,?_⟩
  · have hp := Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
    have h₂ := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) m)
    rcases a.test with (ht|ht)|⟨hu,hs,ht⟩
    · left
      left
      have hh := Nat.cast_lt (α:=ℚ) |>.mpr ht
      push_cast [Nat.cast_sub a.angle] at hh
      have h₁ := mul_lt_mul_of_pos_left hh hp
      push_cast
      linarith only [h₁,h₂]
    · left
      right
      have hh := Nat.cast_lt (α:=ℚ) |>.mpr ht
      push_cast [Nat.cast_sub a.angle] at hh
      have h₁ := mul_lt_mul_of_pos_left hh hp
      push_cast
      linarith only [h₁,h₂]
    · have hq : (q:ℚ) ≤ 680 := by exact_mod_cast hu
      have hs' : (0:ℚ) < l := by exact_mod_cast hs
      refine Or.inr ⟨by linarith,by positivity,?_⟩
      have hh := Nat.cast_lt (α:=ℚ) |>.mpr ht
      push_cast [Nat.cast_sub a.angle] at hh
      have h₁ := mul_lt_mul_of_pos_left hh hp
      unfold JetVolume7111.Third.factor
      push_cast
      linarith only [h₁,h₂]
  · unfold ticket units
    by_cases h : l = 0
    · simp [h]
    simp only [div_eq_zero_iff,Nat.cast_eq_zero,h,false_or,OfNat.ofNat_ne_zero,ite_false]
    push_cast
    linarith only [hD]
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g : ℕ} {q : Tray}

/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift (τ₀ c₀ m : ℕ) := (τ₀*(m+1)-1)/c₀
def reach (q : Tray) (i j δ : ℕ) :=
  width (q.depth i) (q.room i) j (min (limit q i-j) δ)
def tagCap (B lo hi i g : ℕ) :=
  B+hi*(g-i)-lo*(i-g)
def jetCap (q : Tray) (i j δ : ℕ) := q.depth i-j+5*reach q i j δ

theorem shift_le (hratio : τ*c₀ ≤ τ₀*c) (hc : 0 < c) (h₀ : 0 < c₀)
    (ht : c*(k-j) < τ*(m+1)) : k-j ≤ shift τ₀ c₀ m := by
  unfold shift
  apply (Nat.le_div_iff_mul_le h₀).mpr
  have hx := Nat.mul_lt_mul_of_pos_right ht h₀
  have hy := Nat.mul_le_mul_right (m+1) hratio
  have hz : (k-j)*c₀ < τ₀*(m+1) := by
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [hx,hy]
  omega

theorem tag_le {B : ℕ} (hl : lo ≤ b) (hu : b ≤ hi) (hi₀ : i₀ ≤ i)
    (hB : b*i < B) (hg : g ≤ δ) :
    B-b*i-1+b*g+1 ≤ tagCap B lo hi i₀ δ := by
  have h₁ := Nat.mul_le_mul_left b hi₀
  have h₂ := Nat.mul_le_mul_left b hg
  have hB' : B-b*i-1+(b*i+1) = B := by
    rw [Nat.sub_sub,Nat.sub_add_cancel hB]
  unfold tagCap
  by_cases h : i₀ ≤ δ
  · have hh := Nat.mul_le_mul_right (δ-i₀) hu
    rw [Nat.mul_sub] at hh
    rw [Nat.sub_eq_zero_of_le h,mul_zero]
    omega
  · have hh := Nat.mul_le_mul_right (i₀-δ) hl
    have hx := Nat.mul_le_mul_left b (by omega : δ ≤ i₀)
    rw [Nat.mul_sub b] at hh
    rw [Nat.sub_eq_zero_of_le (by omega : δ ≤ i₀),mul_zero,add_zero]
    apply Nat.le_sub_of_add_le
    omega

private lemma subtract_le {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : a-d ≤ b-c := by omega

theorem sizes_le (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hi₀ : i₀ ≤ i) (hj₀ : j₀ ≤ j) (hk : k ≤ limit q i) (hδ : k-j ≤ δ) :
    let r := q.sizes i k j
    r 1 < p ∧ r 0 ≤ jetCap q i₀ j₀ δ ∧ r 1+p*r 2 ≤ p*tagCap q.B lo hi i₀ (reach q i₀ j₀ δ) := by
  have hw : q.room i ≤ q.room i₀ :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
  have hd : q.depth i ≤ q.depth i₀ :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
  let g := width (q.depth i) (q.room i) j (k-j)
  have hlim : limit q i ≤ limit q i₀ := min_le_min hd (Nat.div_le_div_right hw)
  have hk' : k ≤ limit q i₀ := hk.trans hlim
  have hle : k-j ≤ min (limit q i₀-j₀) δ := le_min (subtract_le hk' hj₀) hδ
  have hg : g ≤ reach q i₀ j₀ δ := by
    unfold g reach width
    exact min_le_min
      (Nat.add_le_add (subtract_le hw (Nat.mul_le_mul_left _ hj₀)) (subtract_le hle hj₀))
      (Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hle))
  have hg' : g ≤ q.capW+q.capW/2 := by
    have hw' : q.room i ≤ q.capW := Nat.sub_le _ _
    have hk'' : k ≤ q.capW/2 := (le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
    exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
      ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
  have hc := Nat.mul_le_mul_left q.a hg'
  have ht := tag_le hl hu hi₀ hb hg
  have hr : q.left i+q.a*g < p := by unfold Tray.left;omega
  change q.left i+q.a*g < p ∧ q.depth i-j+5*g ≤ jetCap q i₀ j₀ δ ∧
    q.left i+q.a*g+p*(q.right i+q.b*g) ≤ _
  refine ⟨hr,?_,?_⟩
  · exact Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hg)
  refine le_trans ?_ (Nat.mul_le_mul_left p ht)
  rw [Nat.mul_succ]
  unfold Tray.right
  omega

end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h : ℕ} {q : Tray} {μ : ℚ}

def quoteUnits (p x : ℕ) : ℚ := (p:ℚ)*x/1024^2

/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers (q : Tray) (lo hi τ₀ c₀ cut p M h i j m v : ℕ) : Prop :=
  ∃ i₀ j₀ m₀ δ l u K : ℕ, i₀ ≤ i ∧ j₀ ≤ j ∧ m₀ ≤ m ∧
    (shift τ₀ c₀ m ≤ δ ∨ limit q i₀-j₀ ≤ δ) ∧
    let d := jetCap q i₀ j₀ δ
    let e := tagCap q.B lo hi i₀ (reach q i₀ j₀ δ)
    Stamp d e (cut+m₀+1) M p h l u K ∧ units d e l ≤ v

theorem of_cells (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hc₀ : 0 < c₀) (hc : 0 < c) (ht : τ*c₀ ≤ τ₀*c)
    (hm : 0 ≤ μ) (hr : μ ≤ rate p h) (b : ℕ → ℕ → ℕ)
    (hcell : ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p M h i j m
      (if m < R₀ then b j m else 0)) :
    Table q i τ c cut p (p*M) R₀ μ (fun j m => quoteUnits p (b j m)) := by
  refine ⟨fun _ _ _ _ => by unfold quoteUnits;positivity,?_⟩
  intro j k m hj hk hcost
  obtain ⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩ := hcell j (hj.trans hk) m
  have hs : k-j ≤ δ := by
    rcases hδ with hδ|hδ
    · exact (shift_le ht hc hc₀ hcost).trans hδ
    · have hd : q.depth i ≤ q.depth i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
      have hw : q.room i ≤ q.room i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
      have hx : limit q i ≤ limit q i₀ := min_le_min hd (Nat.div_le_div_right hw)
      omega
  obtain ⟨hA,hD,hE⟩ := sizes_le hl hu ha ha' hb hi₀ hj₀ hk hs
  refine ⟨hA,?_⟩
  obtain ⟨u',s',hu',hl',ha'',hc',hpay⟩ :=
    a.voucher.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
  refine ⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hv
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
    (by norm_num : (0:ℚ) ≤ 1024^2)
  by_cases hh : m < R₀
  · simpa [hh,quoteUnits] using h₂
  simpa [hh] using h₂

end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical
variable {q : Tray} {i j p I₀ R₀ τ t c cut : ℕ}

def boxSix (q : Tray) (i j : ℕ) :=
  jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def driftSix (q : Tray) (I₀ : ℕ) := ∑ i ∈ range I₀, boxSix q (i+1) 0
def tailSix (q : Tray) := ∑ j ∈ range (limit q 0), boxSix q 0 (j+1)
def sumUnits (q : Tray) (I₀ R₀ : ℕ) (b : ℕ → ℕ → ℕ → ℕ) :=
  ∑ i ∈ range I₀, ∑ j ∈ range (limit q i+1), ∑ m ∈ range R₀, b i j m
def spending (q : Tray) (τ t c cut p I₀ R₀ : ℕ) (b : ℕ → ℕ → ℕ → ℕ) :=
  1024^2*(t*driftSix q I₀+τ*cut*boxSix q 0 0+c*tailSix q)+6*τ*p*sumUnits q I₀ R₀ b

lemma box_eq (q : Tray) (i j : ℕ) : (boxSix q i j:ℚ) = 6*rankBox q i j := by
  unfold boxSix rankBox
  rw [← bin_six]; push_cast; rfl

lemma charge_eq (b : ℕ → ℕ → ℕ → ℕ) (q : Tray) (I₀ R₀ p : ℕ) :
    (p:ℚ)*sumUnits q I₀ R₀ b =
      1024^2 * ∑ i ∈ range I₀, volume q i R₀ (fun j m => quoteUnits p (b i j m)) := by
  unfold sumUnits volume quoteUnits
  push_cast
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
  ring

lemma spending_eq (b : ℕ → ℕ → ℕ → ℕ) (q : Tray) (τ t c cut p I₀ R₀ : ℕ) :
    (spending q τ t c cut p I₀ R₀ b:ℚ) =
    6*1024^2 * bill q τ t c cut I₀ R₀ (fun i j m => quoteUnits p (b i j m)) := by
  have h₁ : (driftSix q I₀:ℚ) = 6*∑ i ∈ range I₀, rankBox q (i+1) 0 := by
    unfold driftSix
    simp only [Nat.cast_sum,box_eq,mul_sum]
  have h₂ : (tailSix q:ℚ) = 6*∑ j ∈ range (limit q 0), rankBox q 0 (j+1) := by
    unfold tailSix
    simp only [Nat.cast_sum,box_eq,mul_sum]
  unfold spending bill
  push_cast
  rw [h₁,h₂,box_eq]
  linear_combination 6*(τ:ℚ) * charge_eq b q I₀ R₀ p

lemma surplus {R : ℤ} {b : ℕ → ℕ → ℕ → ℕ}
    (h : 36 * (spending q τ t c cut p I₀ R₀ b:ℤ) < 6*1024^2*R) :
    36 * bill q τ t c cut I₀ R₀ (fun i j m => quoteUnits p (b i j m)) < (R:ℚ) := by
  have hh : 36 * (spending q τ t c cut p I₀ R₀ b:ℚ) < 6*1024^2*(R:ℚ) := by exact_mod_cast h
  rw [spending_eq] at hh
  linarith only [hh]
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
structure Receipt (q : Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee : ℕ)
    (b : ℕ → ℕ → ℕ → ℕ) : Prop where
  tag : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : lo ≤ q.b
  high : q.b ≤ hi
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 6*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < c₀
  motion : 0 < c
  ceiling : τ*c₀ ≤ τ₀*c
  cost : p7000*M + 5000*p7000*q.b ≤ fee*100000000000000
  cover : ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p7000 M top i j m
    (if m < R₀ then b i j m else 0)
  surplus : 36 * (spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
    6*1024^2 * income S q.capD q.capW J (q.A-1) (q.B-1) h


end Iris71.Geo.Radial.Sextic
end
end
section
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry ProximityPrize.Benchmark
open scoped Classical
variable {a : Page} {q : Tray} {D T m l i j i₀ j₀ n δ : ℕ}

theorem divUp_mul (x y : ℕ) (hy : 0 < y) : x ≤ divUp x y * y := by
  unfold divUp
  have h := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
  rw [Nat.succ_mul] at h
  omega

theorem stamp_ok (hm : 0 < m) (ht : a.stampTest D T m l = true) :
    ∃ q K : ℕ, Stamp D T m a.M p7000 a.top l q K := by
  let q := divUp ((9950+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y := 10000-q
  let K := max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  simp only [stampTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hd,hl⟩,hq⟩,ht⟩ := ht
  refine ⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
  · have hy : 0 < y := Nat.sub_pos_of_lt hq
    exact le_trans (divUp_mul _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
  · have hx := divUp_mul ((9950+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000)
      (129*2130706433*m*1024^2) (by positivity)
    change _ ≤ q*129*2130706433*m*1024^2
    simpa only [q,mul_assoc] using hx
  · rcases ht with (h|h)|h
    · exact Or.inl (Or.inl h)
    · left
      right
      change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2) < a.M*m*m*1000*1024^2 at h
      linarith only [h]
    · exact Or.inr h

structure Matches (a : Page) (q : Tray) : Prop where
  six : q.x = 6
  linear : q.y = 1
  total : q.capD = a.D
  room : q.capW = a.W
  tags : q.B = a.B

def cap (a : Page) (i : ℕ) := min (a.D-6*i) ((a.W-i)/2)
theorem Matches.max (h : a.Matches q) (i : ℕ) : limit q i = a.cap i := by
  simp only [limit,cap,Tray.depth,Tray.room,h.six,h.linear,h.total,h.room,one_mul]

def paysAt (a : Page) (q : Tray) (i j n v : ℕ) :=
  Covers q a.lo a.hi a.τ a.c a.cut p7000 a.M a.top i j n v

theorem slot_ok (h : a.Matches q) (hi : i₀ ≤ i) (hj : j₀ ≤ j) (hm : m ≤ n)
    (hd : δ ≤ a.cap i₀-j₀) (hd' : shift a.τ a.c n ≤ δ ∨ a.cap i₀-j₀ ≤ δ)
    (ht : a.slot i₀ j₀ m δ l < reject) :
    a.paysAt q i j n (a.slot i₀ j₀ m δ l) := by
  let x := a.D-6*i₀-j₀
  let y := a.W-i₀-2*j₀
  let g := min (y+(δ-j₀)) (x+2*δ)
  let D := x+5*g
  let T := a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
  have hx : reach q i₀ j₀ δ = g := by
    simp only [reach,h.max,min_eq_right hd,width,Tray.room,Tray.depth,h.total,h.room,h.six,h.linear,one_mul]
    rfl
  have hy : jetCap q i₀ j₀ δ = D := by rw [jetCap,hx,Tray.depth,h.total,h.six]
  have hz : tagCap q.B a.lo a.hi i₀ (reach q i₀ j₀ δ) = T := by rw [hx,h.tags];rfl
  have ht' : a.stampTest D T (a.cut+m+1) l = true := by
    change (if a.stampTest D T (a.cut+m+1) l then units D T l else reject) < reject at ht
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  obtain ⟨u,K,hs⟩ := stamp_ok (Nat.succ_pos _) ht'
  refine ⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw [h.max];exact hd',?_⟩
  dsimp only
  rw [hy,hz]
  refine ⟨hs,?_⟩
  change units D T l ≤ if a.stampTest D T (a.cut+m+1) l then units D T l else reject
  rw [ite_eq_left ht']

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j i₀ j₀ m n u v : ℕ}
def length (a : Page) := 144*a.step
def Paid (a : Page) (q : Tray) (i j m v : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, (∑ k ∈ range a.length, b k) ≤ v ∧
    ∀ k, m ≤ k → a.paysAt q i j k (if k < a.length then b k else 0)

theorem paysAt.mono (h : a.paysAt q i j n u) (hu : u ≤ v) : a.paysAt q i j n v := by
  obtain ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩ := h
  exact ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩

theorem Paid.extend (h : a.Paid q i j (m+a.step) v) (hm : m+a.step ≤ a.length)
    (hs : ∀ k, m ≤ k → k < m+a.step → a.paysAt q i j k u) :
    a.Paid q i j m (a.step*u+v) := by
  obtain ⟨b,hb,hd⟩ := h
  let r := fun k => if k ∈ Ico m (m+a.step) then u else 0
  refine ⟨fun k => r k+b k,?_,?_⟩
  · rw [sum_add_distrib]
    refine Nat.add_le_add ?_ hb
    unfold r
    rw [← sum_filter]
    have hx : (range a.length).filter (fun k => k ∈ Ico m (m+a.step)) = Ico m (m+a.step) := by
      ext k
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
  intro k hk
  by_cases h : k < m+a.step
  · rw [ite_eq_left (h.trans_le hm)]
    apply (hs k hk h).mono
    dsimp only [r]
    rw [ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
    omega
  refine (hd k (by omega)).mono ?_
  split
  · exact Nat.le_add_left _ _
  · exact le_rfl

theorem scan_ok (h : a.Matches q) (hi : i₀ ≤ i) (hj : j₀ ≤ j) (ha : 0 < a.step)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : a.scan i₀ j₀ f m z prior < reject) :
    a.Paid q i j m (a.scan i₀ j₀ f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scan] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let t := a.cap i₀-j₀
    let δ := min t ((a.τ*(m+a.step)-1)/a.c)
    rw [scan] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := slot_ok h hi hj hk (le_rfl : t ≤ a.cap i₀-j₀) (Or.inr le_rfl) ht
      have he : a.slot i₀ j₀ m t 0 = 0 := by
        change a.slot i₀ j₀ m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      have hs : a.slot i₀ j₀ m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine slot_ok h hi hj hk (min_le_left _ _) ?_ hs
      have hh : shift a.τ a.c k ≤ (a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
      unfold cap
      omega
end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j x m v : ℕ}

def least (a : Page) (q : Tray) (i j : ℕ) :=
  sInf {v | a.Paid q i j 0 v ∨ reject ≤ v}

theorem least_paid (h : a.least q i j < reject) : a.Paid q i j 0 (a.least q i j) := by
  have hne : {v | a.Paid q i j 0 v ∨ reject ≤ v}.Nonempty := ⟨reject,Or.inr le_rfl⟩
  exact (show a.Paid q i j 0 (a.least q i j) ∨ reject ≤ a.least q i j from
    Nat.sInf_mem hne).resolve_right h.not_ge

theorem least_le (h : a.Matches q) (ha : 0 < a.step) (hi : i ≤ x) {y : ℕ} (hj : j ≤ y) (z : ℕ) :
    a.least q x y ≤ a.scan i j 144 0 z 0 := by
  apply Nat.sInf_le
  by_cases hn : a.scan i j 144 0 z 0 < reject
  · exact Or.inl (scan_ok h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

theorem take_part {n j r w u : ℕ} (f : ℕ → ℕ) (hn : n ≤ u)
    (h : ∀ y, j ≤ y → f y ≤ w) :
    ∑ y ∈ Ico j n, f y ≤ w * min r (u-j) + ∑ y ∈ Ico (j+r) n, f y := by
  by_cases hj : j ≤ n
  · let b := min (j+r) n
    have hb : j ≤ b := le_min (Nat.le_add_right _ _) hj
    have hc : b ≤ n := min_le_right _ _
    rw [← sum_Ico_consecutive _ hb hc]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico j b, w := sum_le_sum fun _ hy => h _ (mem_Ico.mp hy).1
        _ = w*(b-j) := by rw [sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left w (by unfold b; omega)
    · by_cases ht : j+r ≤ n
      · simp [b,min_eq_left ht]
      simp [b,min_eq_right (le_of_not_ge ht)]
  · rw [Ico_eq_empty_of_le (by omega : n ≤ j),sum_empty]
    exact Nat.zero_le _

theorem cap_le (a : Page) (hi : i ≤ x) : a.cap x ≤ a.cap i := by
  unfold cap;omega

theorem row_ok (h : a.Matches q) (ha : 0 < a.step) (hi : i ≤ x) (w : List ℕ) (j : ℕ)
    (hr : a.row i j w < reject) :
    (∑ y ∈ Ico j (a.cap x+1), a.least q x y) * min a.di (a.stop-i) ≤ a.row i j w := by
  induction w generalizing j with
  | nil =>
    rw [row] at hr ⊢
    split at hr
    next hh =>
      have hx : a.cap i < j := hh
      rw [Ico_eq_empty_of_le (Nat.succ_le_of_lt ((cap_le a hi).trans_lt hx)),sum_empty,zero_mul]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons z zs ih =>
    rw [row] at hr ⊢
    have hh := take_part (r:=a.dj) (a.least q x) (Nat.succ_le_succ (cap_le a hi))
      (fun y hy => least_le h ha hi (j:=j) hy z)
    refine le_trans (Nat.mul_le_mul_right _ hh) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
      (ih _ ((Nat.le_add_left _ _).trans_lt hr))

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v : ℕ}
def line (a : Page) (q : Tray) (i : ℕ) := ∑ y ∈ range (a.cap i+1), a.least q i y

theorem line_ok (h : a.Matches q) (ha : 0 < a.step) (w : List ℕ) (i : ℕ)
    (hr : a.row i 0 w < reject) :
    ∑ x ∈ Ico i (min a.stop (i+a.di)), a.line q x ≤ a.row i 0 w := by
  let n := min a.di (a.stop-i)
  have hn : #(Ico i (min a.stop (i+a.di))) = n := by rw [Nat.card_Ico];unfold n;omega
  by_cases h₀ : n = 0
  · rw [card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ Ico i (min a.stop (i+a.di)), a.row i 0 w := by
      apply sum_le_sum
      intro x hx
      have hh := row_ok h ha (mem_Ico.mp hx).1 w 0 hr
      have he : Ico 0 (a.cap x+1) = range (a.cap x+1) := by ext;simp
      rw [he] at hh
      exact hh
    _ = _ := by rw [sum_const,hn,smul_eq_mul,mul_comm]

theorem rows_ok (h : a.Matches q) (ha : 0 < a.step) (w : List (List ℕ)) (i : ℕ)
    (hr : a.rows i w < reject) :
    ∑ x ∈ Ico i (min a.stop (i+a.di*w.length)), a.line q x ≤ a.rows i w := by
  induction w generalizing i with
  | nil =>
    rw [List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
    exact Nat.zero_le _
  | cons w ws ih =>
    rw [rows] at hr ⊢
    have h₁ := line_ok h ha w i ((Nat.le_add_right _ _).trans_lt hr)
    have h₂ := ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
    rw [List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
    by_cases ht : i+a.di ≤ a.stop
    · rw [min_eq_right ht] at h₁
      rw [← sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
      exact Nat.add_le_add h₁ h₂
    · rw [min_eq_left (by omega : a.stop ≤ i+a.di+a.di*ws.length)]
      rw [min_eq_left (by omega : a.stop ≤ i+a.di)] at h₁
      exact h₁.trans (Nat.le_add_right _ _)

def Audit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.line q x ≤ v

theorem gather (w : List (List ℕ))
    (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
    a.Audit i j v := by
  obtain ⟨h,hv,ha,hij,hj,hk⟩ := ht
  refine ⟨hij,fun q hq => le_trans ?_ ((rows_ok hq ha w i (h.trans_lt hv)).trans h)⟩
  apply sum_le_sum_of_subset
  intro x hx
  simp only [mem_Ico,lt_min_iff] at hx ⊢
  omega

theorem Audit.append (h : a.Audit i j u) (h' : a.Audit j k v) : a.Audit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem Stamped.audit (h : a.Stamped i j v) : a.Audit i j v := by
  induction h with
  | gather w ht => exact Page.gather w ht
  | append _ _ hl hr => exact hl.append hr

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v I₀ : ℕ}

theorem Audit.afford (h : a.Audit 0 a.stop v) (hv : v < reject)
    (hq : a.Matches q) (hi : I₀ ≤ a.stop) :
    ∃ b : ℕ → ℕ → ℕ → ℕ, sumUnits q I₀ a.length b ≤ v ∧
      ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, a.paysAt q i j m (if m < a.length then b i j m else 0) := by
  have hh : ∑ x ∈ range I₀, a.line q x ≤ v := by
    refine le_trans ?_ (h.2 q hq)
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
  have paid (i : ℕ) (hi : i < I₀) (j : ℕ) (hj : j ≤ limit q i) :
      a.Paid q i j 0 (a.least q i j) := by
    rw [hq.max] at hj
    have hx : a.line q i ≤ ∑ x ∈ range I₀, a.line q x :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    have hy : a.least q i j ≤ a.line q i :=
      single_le_sum (f:=a.least q i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact least_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
  unfold Paid at paid
  choose! b hb hc using paid
  refine ⟨b,?_,fun i hi j hj m => hc i hi j hj m (Nat.zero_le _)⟩
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  unfold line
  rw [← hq.max]
  exact sum_le_sum fun j hj => hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))

open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable {h J S τ c fee : ℕ}
structure Within (a : Page) (q : Tray) (τ c I₀ fee : ℕ) : Prop where
  matchesTray : a.Matches q
  positive : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : a.lo ≤ q.b
  high : q.b ≤ a.hi
  bound : I₀ ≤ a.stop
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 6*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < a.c
  motion : 0 < c
  ceiling : τ*a.c ≤ a.τ*c
  cost : p7000*a.M + 5000*p7000*q.b ≤ fee*100000000000000

def totalSix (a : Page) (q : Tray) (τ t c I₀ v : ℕ) :=
  1024^2*(t*driftSix q I₀+τ*a.cut*boxSix q 0 0+c*tailSix q)+6*τ*p7000*v

theorem Audit.receipt (ok : a.Audit 0 a.stop v) (hv : v < reject) (fit : a.Within q τ c I₀ fee)
    (hs : 36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
      6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h) :
    ∃ b, Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b := by
  obtain ⟨b,hb,hc⟩ := ok.afford hv fit.matchesTray fit.bound
  refine ⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
    fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
  have hh : spending q τ (2*h) c a.cut p7000 I₀ a.length b ≤ a.totalSix q τ (2*h) c I₀ v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Sextic.Page
end
end
