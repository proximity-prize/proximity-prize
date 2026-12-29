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

end Iris71.Geo.Radial.Sextic.Page
end
end

-- Diagonal page audit soundness proofs adapted from Meganpark's public 71.13 tree b4cd62dc0,
-- generalized to quoteHeight71 and extended with scanFlatPrefix_eq and DiagStamped.audit.
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v : ℕ}

private theorem letN_eq (n : ℕ) (k : ℕ → ℕ) : letN n k = k n := by
  cases n <;> rfl

private theorem minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN
  cases h : Nat.ble x y
  · have hnot : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    exact (Nat.min_eq_right (Nat.le_of_not_ge hnot)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm

private theorem qg_div (x y : ℕ) : Nat.div x y = x / y := rfl
private theorem qg_mod (x y : ℕ) : Nat.mod x y = x % y := rfl
private theorem cond_eq_ite (b : Bool) (x y : ℕ) :
    cond b x y = if b = true then x else y := by
  cases b <;> rfl

private theorem divUp_le_iff {x y k : ℕ} (hy : 0 < y) : divUp x y ≤ k ↔ x ≤ k * y := by
  unfold divUp
  constructor
  · intro h
    have h1 : x + y - 1 < k * y + y := by
      have := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_of_le h)
      rwa [Nat.succ_mul] at this
    have hpos : 1 ≤ x + y := Nat.le_trans hy (Nat.le_add_left y x)
    have h2 : x + y ≤ k * y + y :=
      Nat.le_of_lt_succ (by rw [← Nat.sub_add_cancel hpos]; exact Nat.succ_lt_succ h1)
    exact Nat.le_of_add_le_add_right h2
  · intro h
    have hle : x + y ≤ k * y + y := Nat.add_le_add_right h y
    have hpos : 0 < x + y := Nat.lt_of_lt_of_le hy (Nat.le_add_left y x)
    have h1 : x + y - 1 < (k + 1) * y := by
      rw [Nat.succ_mul]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos (Nat.zero_lt_one)) hle
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hy).mpr h1)

private theorem q_le_680_iff (qtop D l m : ℕ) (hm : 0 < m) :
    divUp ((9950 + qtop) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000) (129 * 2130706433 * m * 1024 ^ 2) ≤ 680 ↔
      (9950 + qtop) * 78125 * D * (1048576 - l * l) ≤ 1531130415536209920 * m := by
  have hd : 0 < 129 * 2130706433 * m * 1024 ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.blt_eq.mp rfl) hm) (Nat.blt_eq.mp rfl)
  rw [divUp_le_iff hd]
  have hsq : 1024 ^ 2 - l ^ 2 = 1048576 - l * l := by
    rw [show (1024 : ℕ) ^ 2 = 1048576 from rfl, Nat.pow_two]
  have hlhs : (9950 + qtop) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000 =
      ((9950 + qtop) * 78125 * D * (1048576 - l * l)) * 128 := by
    rw [hsq]
    calc (9950 + qtop) * 1000 * D * (1048576 - l * l) * 10000
        = (9950 + qtop) * D * (1048576 - l * l) * (1000 * 10000) := by ac_rfl
      _ = (9950 + qtop) * D * (1048576 - l * l) * (78125 * 128) := by rw [show (1000 : ℕ) * 10000 = 78125 * 128 from rfl]
      _ = ((9950 + qtop) * 78125 * D * (1048576 - l * l)) * 128 := by ac_rfl
  have hrhs : 680 * (129 * 2130706433 * m * 1024 ^ 2) =
      (1531130415536209920 * m) * 128 := by
    calc 680 * (129 * 2130706433 * m * 1024 ^ 2)
        = (680 * (129 * 2130706433 * 1024 ^ 2)) * m := by ac_rfl
      _ = (1531130415536209920 * 128) * m := by rw [show (680 : ℕ) * (129 * 2130706433 * 1024 ^ 2) = 1531130415536209920 * 128 from rfl]
      _ = (1531130415536209920 * m) * 128 := by ac_rfl
  rw [hlhs, hrhs]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.blt_eq.mp rfl), fun h => Nat.mul_le_mul_right 128 h⟩

private theorem K_eq_8900_of_q_le_681 {q : ℕ} (hq : q ≤ 681) :
    max 8900 (divUp (10000 * (4000 * 10000 + 4001 * (10000 - q))) ((10000 - q) ^ 2)) = 8900 := by
  apply Nat.max_eq_left
  have hy : 9319 ≤ 10000 - q := by omega
  have hypos : 0 < 10000 - q := Nat.lt_of_lt_of_le (Nat.blt_eq.mp rfl) hy
  have hy2 : 0 < (10000 - q) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hypos hypos
  rw [divUp_le_iff hy2, Nat.pow_two]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hy
  rw [hk]
  have h1 : 10000 * (4000 * 10000 + 4001 * (9319 + k)) = 772853190000 + 40010000 * k := by
    rw [Nat.mul_add 4001, Nat.mul_add 10000, Nat.mul_add 10000, ← Nat.mul_assoc 10000 4001 k]
    have c1 : 10000 * (4000 * 10000) + 10000 * (4001 * 9319) = 772853190000 := rfl
    have c2 : 10000 * 4001 = 40010000 := rfl
    rw [← Nat.add_assoc, c1, c2]
  have h2 : 8900 * ((9319 + k) * (9319 + k)) =
      772909472900 + 165878200 * k + 8900 * (k * k) := by
    have hs : (9319 + k) * (9319 + k) = 86843761 + 18638 * k + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : 9319 * 9319 = 86843761 := rfl
      have c2 : 9319 * k + k * 9319 = 18638 * k := by
        rw [Nat.mul_comm k 9319, ← Nat.add_mul]
      rw [c1, Nat.add_assoc, ← Nat.add_assoc (9319 * k), c2, ← Nat.add_assoc]
    rw [hs, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 8900 18638 k]
  rw [h1, h2]
  have hk_le : 40010000 * k ≤ 165878200 * k := Nat.mul_le_mul_right k (Nat.ble_eq.mp rfl)
  have hbase : 772853190000 ≤ 772909472900 := Nat.ble_eq.mp rfl
  exact Nat.le_trans (Nat.add_le_add hbase hk_le) (Nat.le_add_right _ _)

private theorem decide_lt_eq_blt (x y : ℕ) : decide (x < y) = Nat.blt x y := by
  cases hb : Nat.blt x y
  · rw [decide_eq_false_iff_not]; intro hlt; have := Nat.blt_eq.mpr hlt; rw [hb] at this; cases this
  · rw [decide_eq_true_eq]; exact Nat.blt_eq.mp hb

private theorem decAnd116 (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  by_cases p : P <;> simp [p]

private theorem short113_eq (a : Page) {D T m l : ℕ} (hm : 0 < m)
    (hD : D < 2130706433) (hl : l ≤ 1024)
    (hq : (9950 + quoteHeight71 a.top) * 78125 * D * (1048576 - l * l) ≤ 1531130415536209920 * m) :
    short113 (a.M*1048576000) (D*T) ((T+1)*1048576000) m l (l*l) = a.stampTest D T m l := by
  have hq' := (q_le_680_iff (quoteHeight71 a.top) D l m hm).mpr hq
  have hK := K_eq_8900_of_q_le_681 (hq'.trans (by decide))
  have hqlt : divUp ((9950 + quoteHeight71 a.top) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000)
      (129 * 2130706433 * m * 1024 ^ 2) < 10000 :=
    Nat.lt_of_le_of_lt hq' (by decide)
  unfold stampTest short113
  dsimp only
  rw [hK, decide_eq_true hD, decide_eq_true hl, decide_eq_true hqlt]
  have he : (T+1)*m*1000*1024^2 = (T+1)*1048576000*m := by
    rw [show (1024 : ℕ)^2 = 1048576 from rfl,show (1048576000 : ℕ) = 1000*1048576 from rfl]
    ac_rfl
  have ht : a.M*m*m*1000*1024^2 = a.M*1048576000*m*m := by
    rw [show (1024 : ℕ)^2 = 1048576 from rfl,show (1048576000 : ℕ) = 1000*1048576 from rfl]
    ac_rfl
  have he3 (x : ℕ) : 3*x*1024 = 3072*x := by ring
  have ht3 (x : ℕ) : x*1024 = 1024*x := by ring
  have hl2 : 1000*l^2 = 1000*(l*l) := by rw [Nat.pow_two]
  have hl1 : 5200*l*1024 = 5324800*l := by ring
  rw [he,ht,he3,ht3 (a.M*1048576000*m*m),hl2,hl1]
  simp only [Bool.true_and,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,hq',true_and,
    decAnd116,decide_lt_eq_blt,show (8900:ℕ)*1024 = 9113600 from rfl,
    show (8900:ℕ)*1024^2 = 9332326400 from rfl]
  rw [Bool.or_comm]

private theorem slotConstDT_eq (a : Page) {D T m l : ℕ} (hm : 0 < m) (hD : D < 2130706433) :
    slotConstDT a (a.M * 1048576000) D T ((9950 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) m l =
      if a.stampTest D T m l then (if l = 0 then 0 else D * T * l * l + (T + 1) * 1024 ^ 2) else reject := by
  unfold slotConstDT
  rw [letN_eq]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  have hs (x y t : ℕ) (i : ℕ) : cond (Nat.beq i 0) 0 (x*(i*i)+y*t) =
        (if i=0 then 0 else x*i*i+y*t) := by
    rw [Nat.mul_assoc x]
    cases i with
    | zero => rfl
    | succ k => rw [if_neg (Nat.succ_ne_zero _)];rfl
  have hl (x y a b : Bool) (h : x = true → y = true → a = b) :
      cond (x && y) a b = b := by
    cases x <;> cases y <;> first | rfl | exact h rfl rfl
  rw [show (1024:ℕ)^2=1048576 from rfl,hs]
  have ha := hl (Nat.ble l 1024)
      (Nat.ble ((9950+quoteHeight71 a.top)*78125*D*(1048576-l*l)) (1531130415536209920*m))
      _ _ (fun u v => short113_eq a (T:=T) hm hD (Nat.ble_eq.mp u) (Nat.ble_eq.mp v))
  rw [ha]
  exact cond_eq_ite _ _ _

private theorem slotFast_eq (a : Page) (i j m δ l : ℕ) :
    slotFast a ((9950 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi i j
      (a.D - 6 * i - j) (a.W - i - 2 * j) (a.cut + m + 1) δ l = a.slot i j m δ l := by
  unfold slotFast slot
  dsimp only
  rw [letN_eq, letN_eq, minN_eq]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  let g := min (a.W - i - 2 * j + (δ - j)) (a.D - 6 * i - j + 2 * δ)
  let D := a.D - 6 * i - j + 5 * g
  cases hD : Nat.blt D 2130706433
  · have hnot : ¬ D < 2130706433 := fun h => by rw [Nat.blt_eq.mpr h] at hD; cases hD
    have hst : a.stampTest D (a.B + a.hi * (g - i) - a.lo * (i - g)) (a.cut + m + 1) l = false := by
      unfold stampTest; dsimp only; rw [decide_eq_false hnot]; simp only [Bool.false_and]
    rw [hst]; rfl
  · have hD' : D < 2130706433 := Nat.blt_eq.mp hD
    rw [letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
    exact slotConstDT_eq a (Nat.succ_pos _) hD'

private def stepNext (l rest prior : ℕ) : ℕ × ℕ :=
  match Nat.beq rest 1 with
  | true => (1, 0)
  | false =>
    let u := Nat.mod rest 8
    let rest' := Nat.div rest 8
    match Nat.beq u 7 with
    | true => (Nat.mod rest' 2048, Nat.div rest' 2048)
    | false =>
      let nl := match Nat.beq u 6 with
        | true => 0
        | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
      match Nat.blt nl 2048 with
      | true => (nl, rest')
      | false => (Nat.mod nl 2048, Nat.add rest' (Nat.div nl 2048))

private theorem stepNext_eq {l rest prior : ℕ} (hl : l < 2048) :
    let p := stepNext l rest prior
    p.1 < 2048 ∧ p.2 * 2048 + p.1 = advance (rest * 2048 + l) prior := by
  have hzdiv : (rest * 2048 + l) / 2048 = rest := by omega
  have hzmod : (rest * 2048 + l) % 2048 = l := by omega
  unfold stepNext advance
  dsimp only
  rw [hzdiv, hzmod]
  cases hr1 : Nat.beq rest 1
  · have hne1 : rest ≠ 1 := fun h => by rw [h] at hr1; cases hr1
    rw [if_neg hne1]
    simp only [qg_mod, qg_div]
    cases hu7 : Nat.beq (rest % 8) 7
    · have hne7 : rest % 8 ≠ 7 := fun h => by rw [h] at hu7; cases hu7
      rw [if_neg hne7]
      dsimp only
      cases hu6 : Nat.beq (rest % 8) 6
      · have hne6 : rest % 8 ≠ 6 := fun h => by rw [h] at hu6; cases hu6
        rw [if_neg hne6]
        dsimp only
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
        let nl := 2 * l + 1 - prior - rest % 8
        cases hlt : Nat.blt nl 2048
        · dsimp only
          refine ⟨Nat.mod_lt _ (by decide), ?_⟩
          rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (nl / 2048) 2048, Nat.div_add_mod]
        · have hlt' : nl < 2048 := Nat.blt_eq.mp hlt
          dsimp only; exact ⟨hlt', rfl⟩
      · have heq6 : rest % 8 = 6 := Nat.beq_eq.mp hu6
        rw [if_pos heq6]
        dsimp only
        rw [show Nat.blt 0 2048 = true from rfl]
        dsimp only
        exact ⟨by decide, by rw [Nat.add_zero]⟩
    · have heq7 : rest % 8 = 7 := Nat.beq_eq.mp hu7
      rw [if_pos heq7]
      dsimp only
      refine ⟨Nat.mod_lt _ (by decide), ?_⟩
      rw [Nat.mul_comm ((rest / 8) / 2048) 2048, Nat.div_add_mod]
  · have heq1 : rest = 1 := Nat.beq_eq.mp hr1
    rw [if_pos heq1]
    dsimp only
    exact ⟨by decide, rfl⟩

private theorem scanConst_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hcap : (rad) * a.c < a.τ * (m + a.step))
    (hD : let cap := rad
          let x := a.D - 6 * i - j
          let y0 := a.W - i - 2 * j
          let g := min (y0 + (cap - j)) (x + 2 * cap)
          x + 5 * g < 2130706433) :
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := min (y0 + (cap - j)) (x + 2 * cap)
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    scanConst a (a.M * 1048576000) a.step D T ((9950 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanConst, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := min (y0 + (cap - j)) (x + 2 * cap)
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) = cap := by
      apply Nat.min_eq_left
      exact (Nat.le_div_iff_mul_le hc).mpr (Nat.le_sub_one_of_lt hcap)
    have hcap_next : cap * a.c < a.τ * (m + a.step + a.step) :=
      Nat.lt_of_lt_of_le hcap (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
      simp only [Nat.add_eq]; omega
    have hslot (ll : ℕ) :
        slotConstDT a (a.M * 1048576000) D T ((9950 + quoteHeight71 a.top) * 78125 * D) (D * T)
          ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
        a.slot i j m cap ll := by
      rw [slotConstDT_eq a (Nat.succ_pos _) hD]; rfl
    cases rest with
    | zero =>
      rw [scanConst, scanD850]
      dsimp only
      cases hl1 : Nat.beq l 1
      · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
        have hz1 : 0 * 2048 + l ≠ 1 := by omega
        have hzmod : (0 * 2048 + l) % 2048 = l := by omega
        rw [if_neg hz1, hδ, hzmod]
        dsimp only
        rw [letN_eq, hslot, hm_next]
        have hadv : advance (0 * 2048 + l) prior =
            (match Nat.blt (2 * l + 1 - prior) 2048 with
             | true => 0 * 2048 + (2 * l + 1 - prior)
             | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
          unfold advance
          have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
          rw [h0, hzmod]
          dsimp only
          simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
            show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
            Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
          cases Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
          · rfl
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
        cases hlt : Nat.blt (2 * l + 1 - prior) 2048
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
      · have heq1 : l = 1 := Nat.beq_eq.mp hl1
        have hz1 : 0 * 2048 + l = 1 := by omega
        rw [if_pos hz1]
        dsimp only
        rw [letN_eq, hslot]
        simp only [Nat.add_eq, Nat.mul_eq]
        rfl
    | succ r' =>
      have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
      have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
      rw [scanConst, scanD850]
      dsimp only
      rw [if_neg hz1, hδ, hzmod, letN_eq, hslot, hm_next]
      have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
      unfold stepNext at hst
      dsimp only at hst
      cases hr1 : Nat.beq (r' + 1) 1
      · rw [hr1] at hst; dsimp only at hst
        dsimp only; rw [letN_eq, letN_eq]
        cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
        · rw [hu7] at hst; dsimp only at hst
          dsimp only
          cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
            rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hu7] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
      · rw [hr1] at hst; dsimp only at hst
        dsimp only
        rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private theorem scanLoop_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048) :
    let cap := rad
    scanLoop a ((9950 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi a.c a.step
      i j (a.D - 6 * i - j) (a.W - i - 2 * j) cap (cap * a.c) (a.τ * a.step)
      n (a.cut + m + 1) (a.τ * (m + a.step)) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanLoop, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    rw [scanLoop.eq_def]
    dsimp only
    cases hblt : Nat.blt (cap * a.c) (a.τ * (m + a.step))
    · have hle : a.τ * (m + a.step) ≤ cap * a.c :=
        Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at hblt; cases hblt
      have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) = (a.τ * (m + a.step) - 1) / a.c := by
        apply Nat.min_eq_right
        exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_comm cap a.c ▸ hle))
      have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
        simp only [Nat.add_eq]; omega
      have htm_next : Nat.add (a.τ * (m + a.step)) (a.τ * a.step) = a.τ * (m + a.step + a.step) := by
        simp only [Nat.add_eq, Nat.mul_add]
      dsimp only
      cases rest with
      | zero =>
        rw [scanD850]
        dsimp only
        cases hl1 : Nat.beq l 1
        · dsimp only
          have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
          have hz1 : 0 * 2048 + l ≠ 1 := by omega
          have hzmod : (0 * 2048 + l) % 2048 = l := by omega
          rw [if_neg hz1, hδ, hzmod, letN_eq, letN_eq, slotFast_eq, hm_next, htm_next]
          have hadv : advance (0 * 2048 + l) prior =
              (match Nat.blt (2 * l + 1 - prior) 2048 with
               | true => 0 * 2048 + (2 * l + 1 - prior)
               | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
            unfold advance
            have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
            rw [h0, hzmod]; dsimp only
            simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
              show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
              Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
            cases Nat.blt (2 * l + 1 - prior) 2048
            · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
            · rfl
          simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
          cases hlt : Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)), hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
          · dsimp only; rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt), hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          have heq1 : l = 1 := Nat.beq_eq.mp hl1
          have hz1 : 0 * 2048 + l = 1 := by omega
          rw [if_pos hz1, letN_eq, slotFast_eq]
          simp only [Nat.add_eq, Nat.mul_eq]
      | succ r' =>
        have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
        have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
        rw [scanD850]
        dsimp only
        rw [if_neg hz1, hδ, hzmod, letN_eq, letN_eq, slotFast_eq, hm_next, htm_next]
        have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
        unfold stepNext at hst
        dsimp only at hst
        cases hr1 : Nat.beq (r' + 1) 1
        · rw [hr1] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
          · rw [hu7] at hst; dsimp only at hst
            dsimp only
            cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
              rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu7] at hst; dsimp only at hst
            dsimp only; rw [letN_eq, letN_eq]
            rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hr1] at hst; dsimp only at hst
          dsimp only
          rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
    · have hcap' : cap * a.c < a.τ * (m + a.step) := Nat.blt_eq.mp hblt
      dsimp only
      rw [letN_eq, letN_eq, minN_eq]
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      cases hD : Nat.blt (a.D - 6 * i - j + 5 * min (a.W - i - 2 * j + (cap - j)) (a.D - 6 * i - j + 2 * cap)) 2130706433
      · dsimp only
        have hm0 : a.cut + m + 1 - a.cut - 1 = m := by omega
        rw [hm0, Nat.mul_comm 2048 rest]
      · have hD' := Nat.blt_eq.mp hD
        dsimp only
        rw [letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
        exact scanConst_eq a hc rad i j (n + 1) m l rest prior acc hl hcap' hD'

private theorem scanFlat20_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hx : a.W-i-2*j ≤ a.D-6*i-j)
    (good : rad ≤ j ∨ a.τ*(144*a.step) ≤ (j+1)*a.c)
    (hd : a.D-6*i-j + 5*(a.W-i-2*j) < 2130706433)
    (hcap : m+n*a.step ≤ 144*a.step) :
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := y0
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    scanFlat20 a (fun mm => slotFast a ((9950+quoteHeight71 a.top)*78125) (a.M*1048576000) a.B a.lo a.hi i j x y0 mm cap 0)
      (a.M * 1048576000) a.step D T ((9950 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanFlat20, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := y0
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    rw [Nat.succ_mul] at hcap
    have hcap_next : m + a.step + n*a.step ≤ 144*a.step := by omega
    have hδ : min cap ((a.τ*(m+a.step)-1)/a.c) ≤ j := by
      rcases good with hc'|hh
      · exact (min_le_left ..).trans hc'
      apply (min_le_right ..).trans
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hc).mpr
      have h1 := (Nat.mul_le_mul_left a.τ (show m+a.step ≤ 144*a.step by omega)).trans hh
      change a.τ*(m+a.step)-1 < (j+1)*a.c
      have h2 : 0 < (j+1)*a.c := Nat.mul_pos (Nat.succ_pos j) hc
      omega
    have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
      simp only [Nat.add_eq]; omega
    have hslot (ll : ℕ) :
        slotConstDT a (a.M * 1048576000) D T ((9950 + quoteHeight71 a.top) * 78125 * D) (D * T)
          ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
        a.slot i j m (min cap ((a.τ*(m+a.step)-1)/a.c)) ll := by
      rw [slotConstDT_eq a (Nat.succ_pos _) hd]
      have hfix : min (y0+(min cap ((a.τ*(m+a.step)-1)/a.c)-j))
          (x+2*min cap ((a.τ*(m+a.step)-1)/a.c)) = y0 := by
        have : y0 ≤ x := hx
        omega
      unfold slot
      dsimp only
      rw [hfix]
    cases rest with
    | zero =>
      rw [scanFlat20, scanD850]
      dsimp only
      cases hl1 : Nat.beq l 1
      · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
        have hz1 : 0 * 2048 + l ≠ 1 := by omega
        have hzmod : (0 * 2048 + l) % 2048 = l := by omega
        rw [if_neg hz1, hzmod]
        dsimp only
        rw [letN_eq, hslot, hm_next]
        have hadv : advance (0 * 2048 + l) prior =
            (match Nat.blt (2 * l + 1 - prior) 2048 with
             | true => 0 * 2048 + (2 * l + 1 - prior)
             | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
          unfold advance
          have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
          rw [h0, hzmod]
          dsimp only
          simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
            show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
            Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
          cases Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
          · rfl
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
        cases hlt : Nat.blt (2 * l + 1 - prior) 2048
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
      · have heq1 : l = 1 := Nat.beq_eq.mp hl1
        have hz1 : 0 * 2048 + l = 1 := by omega
        rw [if_pos hz1]
        dsimp only
        rw [letN_eq, slotFast_eq]
        simp only [Nat.add_eq, Nat.mul_eq]
    | succ r' =>
      have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
      have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
      rw [scanFlat20, scanD850]
      dsimp only
      rw [if_neg hz1, hzmod, letN_eq, hslot, hm_next]
      have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
      unfold stepNext at hst
      dsimp only at hst
      cases hr1 : Nat.beq (r' + 1) 1
      · rw [hr1] at hst; dsimp only at hst
        dsimp only; rw [letN_eq, letN_eq]
        cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
        · rw [hu7] at hst; dsimp only at hst
          dsimp only
          cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
            rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hu7] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
      · rw [hr1] at hst; dsimp only at hst
        dsimp only
        rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private theorem scanFlatPrefix_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hx : a.W-i-2*j ≤ a.D-6*i-j)
    (hd : a.D-6*i-j + 5*(a.W-i-2*j) < 2130706433) :
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let D := x + 5 * y0
    let T := a.B + a.hi * (y0 - i) - a.lo * (i - y0)
    scanFlatPrefix a ((9950 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi a.c a.step
      i j x y0 cap (cap * a.c) (a.τ * a.step) ((j + 1) * a.c)
      D T ((9950 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) (a.τ * (m + a.step)) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanFlatPrefix, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let D := x + 5 * y0
    let T := a.B + a.hi * (y0 - i) - a.lo * (i - y0)
    rw [scanFlatPrefix.eq_def]
    dsimp only
    cases hle : Nat.ble (a.τ * (m + a.step)) ((j + 1) * a.c)
    · dsimp only
      exact scanLoop_eq a hc rad i j (n + 1) m l rest prior acc hl
    · have htm : a.τ * (m + a.step) ≤ (j + 1) * a.c := Nat.ble_eq.mp hle
      have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) ≤ j := by
        apply (min_le_right ..).trans
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hc).mpr
        change a.τ * (m + a.step) - 1 < (j + 1) * a.c
        have hpos : 0 < (j + 1) * a.c := Nat.mul_pos (Nat.succ_pos j) hc
        omega
      have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
        simp only [Nat.add_eq]; omega
      have htm_next : Nat.add (a.τ * (m + a.step)) (a.τ * a.step) = a.τ * (m + a.step + a.step) := by
        simp only [Nat.add_eq, Nat.mul_add]
      have hslot (ll : ℕ) :
          slotConstDT a (a.M * 1048576000) D T ((9950 + quoteHeight71 a.top) * 78125 * D) (D * T)
            ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
          a.slot i j m (min cap ((a.τ * (m + a.step) - 1) / a.c)) ll := by
        rw [slotConstDT_eq a (Nat.succ_pos _) hd]
        have hfix : min (y0 + (min cap ((a.τ * (m + a.step) - 1) / a.c) - j))
            (x + 2 * min cap ((a.τ * (m + a.step) - 1) / a.c)) = y0 := by
          have : y0 ≤ x := hx
          omega
        unfold slot
        dsimp only
        rw [hfix]
      cases rest with
      | zero =>
        rw [scanD850]
        dsimp only
        cases hl1 : Nat.beq l 1
        · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
          have hz1 : 0 * 2048 + l ≠ 1 := by omega
          have hzmod : (0 * 2048 + l) % 2048 = l := by omega
          rw [if_neg hz1, hzmod]
          dsimp only
          rw [letN_eq, hslot, hm_next, htm_next]
          have hadv : advance (0 * 2048 + l) prior =
              (match Nat.blt (2 * l + 1 - prior) 2048 with
               | true => 0 * 2048 + (2 * l + 1 - prior)
               | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
            unfold advance
            have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
            rw [h0, hzmod]
            dsimp only
            simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
              show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
              Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
            cases Nat.blt (2 * l + 1 - prior) 2048
            · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
            · rfl
          simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
          cases hlt : Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only
            rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide))]
            rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
          · dsimp only
            rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt)]
            rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · have heq1 : l = 1 := Nat.beq_eq.mp hl1
          have hz1 : 0 * 2048 + l = 1 := by omega
          rw [if_pos hz1]
          dsimp only
          rw [letN_eq, slotFast_eq]
          simp only [Nat.add_eq, Nat.mul_eq]
      | succ r' =>
        have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
        have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
        rw [scanD850]
        dsimp only
        rw [if_neg hz1, hzmod, letN_eq, hslot, hm_next, htm_next]
        have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
        unfold stepNext at hst
        dsimp only at hst
        cases hr1 : Nat.beq (r' + 1) 1
        · rw [hr1] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
          · rw [hu7] at hst; dsimp only at hst
            dsimp only
            cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
              rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu7] at hst; dsimp only at hst
            dsimp only; rw [letN_eq, letN_eq]
            rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hr1] at hst; dsimp only at hst
          dsimp only
          rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private theorem scanStart20_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j l r : ℕ) (hl : l < 2048) :
    let cap := rad
    scanStart20 a ((9950 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) (a.τ * a.step) i j
      (a.D - 6*i - j) (a.W - i - 2*j) cap (cap*a.c) l r = a.scanD850 i j rad 144 0 (r*2048+l) 0 := by
  dsimp only
  unfold scanStart20
  cases hcond : Nat.ble (a.W - i - 2 * j) (a.D - 6 * i - j) &&
      Nat.blt (Nat.add (a.D - 6 * i - j) (Nat.mul 5 (a.W - i - 2 * j))) 2130706433
  · have h := scanLoop_eq a hc rad i j 144 0 l r 0 0 hl
    dsimp only at h
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
    exact h
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hcond
    rw [letN_eq]
    simp only [Nat.add_eq, Nat.mul_eq]
    cases hflat : Nat.ble rad j || Nat.ble (144 * (a.τ * a.step)) ((j + 1) * a.c)
    · cases hpref : Nat.ble (a.τ * a.step) ((j + 1) * a.c)
      · have h := scanLoop_eq a hc rad i j 144 0 l r 0 0 hl
        dsimp only at h
        rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
        exact h
      · simp only [letN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
        have h := scanFlatPrefix_eq a hc rad i j 144 0 l r 0 0 hl hcond.1 hcond.2
        dsimp only at h
        rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
        exact h
    · simp only [Bool.or_eq_true, Nat.ble_eq] at hflat
      have ok : rad ≤ j ∨ a.τ * (144 * a.step) ≤ (j + 1) * a.c := by
        rcases hflat with h1 | h2
        · exact Or.inl h1
        · right; rw [← Nat.mul_assoc, Nat.mul_comm a.τ 144, Nat.mul_assoc]; exact h2
      simp only [letN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
      have h := scanFlat20_eq a hc rad i j 144 0 l r 0 0 hl hcond.1 ok hcond.2 (by omega)
      dsimp only at h
      rw [Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
      exact h

theorem evalD850_eq (a : Page) (hc : 0 < a.c) (i j rad z : ℕ) :
    a.evalD850 i j rad z = a.scanD850 i j rad 144 0 z 0 := by
  have h := scanStart20_eq a hc rad i j (z%2048) (z/2048) (Nat.mod_lt z (by decide))
  dsimp only at h
  rw [show z / 2048 * 2048 + z % 2048 = z by omega] at h
  exact h

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j m n z r δ s e x h l b u v k : ℕ}

/-- The three stamp inequalities and the price are monotone in both sizes. -/
theorem shrink850 {d e D E m M p h l Q K : ℕ}
    (h₁ : d ≤ D) (h₂ : e ≤ E) (ht : Stamp D E m M p h l Q K) :
    Stamp d e m M p h l Q K ∧ units d e l ≤ units D E l := by
  have prod := Nat.mul_le_mul h₁ h₂
  have plus := Nat.add_le_add_right h₂ 1
  have cross := Nat.mul_le_mul_right (1024-l) prod
  have edge := Nat.mul_le_mul_right m plus
  constructor
  · refine ⟨ht.positive,h₁.trans_lt ht.power,ht.angle,ht.distance,ht.floor,ht.ceil,?_,?_⟩
    · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))).trans ht.small
    · rcases ht.test with (h|h)|⟨hq,hl,h⟩
      · exact Or.inl (Or.inl (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ cross)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ edge))) h))
      · exact Or.inl (Or.inr (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ cross)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ edge))) h))
      · refine Or.inr ⟨hq,hl,?_⟩
        have hcoef : 5200*l*1024 ≤ 8900*1024^2+1000*l^2 := by
          have h1 : 5200*l*1024 ≤ 5200*1024*1024 :=
            Nat.mul_le_mul_right 1024 (Nat.mul_le_mul_left 5200 ht.angle)
          have h2 : 5200*1024*1024 ≤ 8900*1024^2 := by decide
          exact (h1.trans h2).trans (Nat.le_add_right _ _)
        have bound := Nat.mul_le_mul_left (D*E*(1024-l)-d*e*(1024-l)) hcoef
        rw [Nat.sub_mul, Nat.sub_mul] at bound
        have ha := Nat.mul_le_mul_right (8900*1024^2+1000*l^2) cross
        have hb := Nat.mul_le_mul_right (5200*l*1024) cross
        have hc := Nat.mul_le_mul_right 1024 (Nat.mul_le_mul_left 3
          (Nat.mul_le_mul_right (1024^2) (Nat.mul_le_mul_right 1000 edge)))
        omega
  · unfold units
    split
    · exact le_rfl
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ prod)) (Nat.mul_le_mul_right _ plus)

theorem cap_diag850 (hs : s ≤ i+j) (hi : v ≤ i) (hj : u ≤ j) :
    a.cap i-j ≤ a.radius850 s v u := by
  unfold cap radius850
  omega

theorem diag_geom850 (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (δ : ℕ) :
    let x := a.D-s-5*v
    let y := a.W+v-2*s
    let g := min (y+(δ-u)) (x+2*δ)
    jetCap q i j δ ≤ x+5*g ∧ tagCap q.B a.lo a.hi i (reach q i j δ) ≤
      a.B+a.hi*(g-v)-a.lo*(v-g) := by
  let x := a.D-s-5*v
  let y := a.W+v-2*s
  let g := min (y+(δ-u)) (x+2*δ)
  have hh : reach q i j δ + v ≤ g+i := by
    unfold reach width
    rw [h.max]
    simp only [Tray.room,Tray.depth,h.six,h.linear,h.total,h.room,one_mul]
    unfold g x y
    omega
  constructor
  · unfold jetCap
    simp only [Tray.depth,h.six,h.total]
    change a.D-6*i-j + 5*reach q i j δ ≤ x+5*g
    unfold x
    omega
  · rw [tagCap,h.tags]
    change _ ≤ a.B+a.hi*(g-v)-a.lo*(v-g)
    have h₁ := Nat.mul_le_mul_left a.hi (show reach q i j δ-i ≤ g-v by omega)
    have h₂ := Nat.mul_le_mul_left a.lo (show v-g ≤ i-reach q i j δ by omega)
    omega

theorem diag_slot850 (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (hm : m ≤ n)
    (hd : δ ≤ a.radius850 s v u)
    (hd' : shift a.τ a.c n ≤ δ ∨ a.radius850 s v u ≤ δ)
    (ht : (a.surface850 s v u).slot v u m δ l < reject) :
    a.paysAt q i j n ((a.surface850 s v u).slot v u m δ l) := by
  let b := a.surface850 s v u
  let x := a.D-s-5*v
  let y := a.W+v-2*s
  let g := min (y+(δ-u)) (x+2*δ)
  let D := x+5*g
  let E := a.B+a.hi*(g-v)-a.lo*(v-g)
  have heq : (a.surface850 s v u).slot v u m δ l =
      if b.stampTest D E (a.cut+m+1) l then units D E l else reject := by
    have hx : b.D-6*v-u=x := by unfold b surface850 x;dsimp only;omega
    have hy : b.W-v-2*u=y := by unfold b surface850 y;dsimp only;omega
    change b.slot v u m δ l = _
    rw [slot,hx,hy]
    rfl
  rw [heq] at ht ⊢
  have good : b.stampTest D E (a.cut+m+1) l = true := by
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  rw [ite_eq_left good]
  obtain ⟨Q,K,cert⟩ := stamp_ok (Nat.succ_pos _) good
  refine ⟨i,j,m,δ,l,Q,K,le_rfl,le_rfl,hm,?_,?_⟩
  · rw [h.max]
    exact hd'.imp_right (fun hh => (cap_diag850 hs hi hj).trans hh)
  obtain ⟨hd,he⟩ := diag_geom850 h hj0 hs hi hj δ
  exact shrink850 hd he cert

theorem scanD850_paid (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : (a.surface850 s v u).scanD850 v u (a.radius850 s v u) f m z prior < reject) :
    a.Paid q i j m ((a.surface850 s v u).scanD850 v u (a.radius850 s v u) f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scanD850] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let b := a.surface850 s v u
    let t := a.radius850 s v u
    let δ := min t ((a.τ*(m+a.step)-1)/a.c)
    rw [scanD850] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := diag_slot850 h hj0 hs hi hj hk (le_rfl : t ≤ a.radius850 s v u) (Or.inr le_rfl) ht
      have he : b.slot v u m t 0 = 0 := by
        change b.slot v u m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      change a.paysAt q i j k (b.slot v u m t 0) at hy
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      change a.step*b.slot v u m δ (z%2048) +
        b.scanD850 v u t f (m+a.step) (advance z prior) (z%2048) < reject at ht
      have ht₀ : b.slot v u m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine diag_slot850 h hj0 hs hi hj hk (min_le_left _ _) ?_ ht₀
      have hh : shift a.τ a.c k ≤ (a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
      change shift a.τ a.c k ≤ δ ∨ t ≤ δ
      omega

theorem leastD850 (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step) (hc : 0 < a.c) (z : ℕ) :
    a.least q i j ≤ a.pointD850 s v u z := by
  rw [pointD850, evalD850_eq (a.surface850 s v u) hc]
  apply Nat.sInf_le
  by_cases hn : (a.surface850 s v u).scanD850 v u (a.radius850 s v u) 144 0 z 0 < reject
  · exact Or.inl (scanD850_paid h hj0 hs hi hj ha 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

def lineD850 (a : Page) (q : Tray) (s : ℕ) :=
  ∑ j ∈ Ico (a.low850 s) (a.high850 s (s+1)), a.least q (s-j) j

theorem reindex850 (a : Page) (q : Tray)
    (ht : a.stop ≤ min (a.D/6) a.W + 1) :
    ∑ i ∈ Ico 0 a.stop, a.line q i = ∑ s ∈ Ico 0 a.maxD850, a.lineD850 q s := by
  unfold line lineD850
  rw [Finset.sum_sigma' (σ := fun _ : ℕ => ℕ),Finset.sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine Finset.sum_bij' (fun p _ => ⟨p.1+p.2,p.2⟩) (fun p _ => ⟨p.1-p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,high850] at hp
    simp only [Nat.sub_add_cancel (show j ≤ s by omega)]
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]

def DiagAudit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.lineD850 q x ≤ v

theorem DiagAudit.append (h : a.DiagAudit i j u) (h' : a.DiagAudit j k v) :
    a.DiagAudit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem DiagAudit.done (h : a.DiagAudit 0 j u)
    (ok : a.stop ≤ min (a.D/6) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
    a.Audit 0 a.stop v := by
  refine ⟨Nat.zero_le _,fun q hm => ?_⟩
  rw [reindex850 a q ok.1,← ok.2.1]
  exact (h.2 q hm).trans ok.2.2

theorem triStep101 (n : ℕ) : tri101 (n+1) = tri101 n + n := by
  have hn : n ≤ n*n := by
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.le_mul_of_pos_right n (by omega)
  unfold tri101
  rw [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_sub, Nat.mul_one]
  omega

theorem sumClip101 (k : ℕ) (h : s ≤ e) :
    clip101 s e k = ∑ x ∈ Ico s e, (k-(x+1)) := by
  have ht : tri101 (k-s) = (∑ x ∈ Ico s e, (k-(x+1))) + tri101 (k-e) := by
    induction e, h using Nat.le_induction with
    | base => simp
    | succ e he ih =>
      rw [sum_Ico_succ_top he]
      by_cases hk : e < k
      · rw [show k-e = k-(e+1)+1 by omega, triStep101] at ih
        omega
      rw [show k-e = 0 by omega] at ih
      rw [show k-(e+1) = 0 by omega]
      omega
  unfold clip101
  omega

theorem weight_eq101 (h : s ≤ e) (hl : l ≤ b) :
    weight101 s e l b = ∑ x ∈ Ico s e, (min b (x+1)-l) := by
  have ht : (e-s)*(b-l)+clip101 s e l =
      (∑ x ∈ Ico s e, (min b (x+1)-l)) + clip101 s e b := by
    rw [sumClip101 l h, sumClip101 b h, ← sum_add_distrib,
      show (e-s)*(b-l) = ∑ _x ∈ Ico s e, (b-l) by rw [sum_const,Nat.card_Ico,smul_eq_mul],
      ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by omega)
  unfold weight101
  omega

theorem rowT101_ok (hm : a.Matches q) (ha : 0 < a.step) (hc : 0 < a.c)
    (hs : s ≤ e) (w : List (ℕ × ℕ))
    (hr : a.rowT101 s e (a.high850 s e) l w < reject) :
    ∑ x ∈ Ico s e, ∑ j ∈ Ico (max l (a.low850 x)) (a.high850 x (x+1)), a.least q (x-j) j ≤
      a.rowT101 s e (a.high850 s e) l w := by
  induction w generalizing l with
  | nil =>
    rw [rowT101] at hr
    split at hr
    · have he : ∀ x ∈ Ico s e, a.high850 x (x+1) ≤ max l (a.low850 x) := by
        intro x hx
        rw [mem_Ico] at hx
        unfold high850 at *
        omega
      rw [sum_eq_zero (fun x hx => by rw [Ico_eq_empty_of_le (he x hx),sum_empty])]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons w ws ih =>
    rcases w with ⟨b,z⟩
    rw [rowT101] at hr ⊢
    have hb : l ≤ b := by
      by_contra hb
      rw [if_neg hb] at hr
      exact (lt_irrefl _) hr
    rw [if_pos hb] at hr ⊢
    have htail := ih ((Nat.le_add_left _ _).trans_lt hr)
    refine le_trans ?_ (Nat.add_le_add le_rfl htail)
    rw [weight_eq101 hs hb, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [mem_Ico] at hx
    let lns := max l (a.low850 x)
    let hnx := a.high850 x (x+1)
    let yn := max b (a.low850 x)
    change ∑ j ∈ Ico lns hnx, a.least q (x-j) j ≤ _
    by_cases hL : hnx ≤ lns
    · rw [Ico_eq_empty_of_le hL,sum_empty]
      exact Nat.zero_le _
    have hLY : lns ≤ yn := max_le_max_right _ hb
    rw [← sum_Ico_consecutive _ (show lns ≤ min yn hnx by omega) (min_le_right _ _)]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico lns (min yn hnx), a.pointD850 s (s+1-b) l z := by
          apply sum_le_sum
          intro j hj
          simp only [mem_Ico,lns,yn,hnx,low850,high850] at hj
          exact leastD850 hm (by omega) (by omega) (by omega) (by omega) ha hc z
        _ ≤ _ := by
          rw [sum_const,Nat.card_Ico,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by unfold lns yn hnx high850;omega)
    · by_cases hy : yn ≤ hnx
      · rw [min_eq_left hy]
      rw [min_eq_right (le_of_not_ge hy),Ico_self,sum_empty]
      exact Nat.zero_le _

theorem gatherT101 (w : List (ℕ × ℕ))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s < e ∧ v < reject ∧
      a.rowT101 s e (a.high850 s e) (a.low850 s) w ≤ v) : a.DiagAudit s e v := by
  obtain ⟨ha,hc,hs,hv,hw⟩ := cert
  refine ⟨hs.le,fun q hm => le_trans ?_ hw⟩
  refine le_trans ?_ (rowT101_ok hm ha hc hs.le w (hw.trans_lt hv))
  apply sum_le_sum
  intro x hx
  rw [mem_Ico] at hx
  have he : a.low850 s ≤ a.low850 x := by unfold low850;omega
  rw [max_eq_right he]
  exact le_rfl

theorem packT101_ok (ds : ℕ) (xs : List (List (ℕ × ℕ)))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧
      a.packT101 e ds s xs ≤ v) : a.DiagAudit s e v := by
  induction xs generalizing s v with
  | nil =>
    obtain ⟨_,_,hs,_,hv,hw⟩ := cert
    rw [packT101] at hw
    split at hw
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le (by omega),sum_empty];exact Nat.zero_le _⟩
    exact False.elim ((not_lt_of_ge hw) hv)
  | cons w ws ih =>
    obtain ⟨ha,hc,hs,hd,hv,hw⟩ := cert
    by_cases he : e ≤ s
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le he,sum_empty];exact Nat.zero_le _⟩
    rw [packT101] at hw
    let t := min (s+ds) e
    let b := a.rowT101 s t (a.high850 s t) (a.low850 s) w
    let u := a.packT101 e ds t ws
    change b+u ≤ v at hw
    have hb : a.DiagAudit s t b :=
      gatherT101 w ⟨ha,hc,by unfold t;omega,by omega,le_rfl⟩
    have hu : a.DiagAudit t e u :=
      ih ⟨ha,hc,min_le_right _ _,hd,by omega,le_rfl⟩
    exact ⟨hs,fun q hq => ((hb.append hu).2 q hq).trans hw⟩

theorem DiagStamped.audit (h : a.DiagStamped s e v) : a.DiagAudit s e v := by
  induction h with
  | packT101 ds xs cert => exact packT101_ok ds xs cert
  | append _ _ hl hr => exact hl.append hr

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
variable {a : Page} {i j v : ℕ}
theorem Stamped.audit (h : a.Stamped i j v) : a.Audit i j v := by
  induction h with
  | gather w ht => exact Page.gather w ht
  | append _ _ hl hr => exact hl.append hr
  | diag d ok => exact d.audit.done ok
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
