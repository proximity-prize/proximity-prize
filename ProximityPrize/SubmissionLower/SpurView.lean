import ProximityPrize.SubmissionLower.Diagonal5
import ProximityPrize.SubmissionLower.SpurStencil
import ProximityPrize.SubmissionLower.SpurSlices
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h : ℕ} {q : Tray} {μ : ℚ}

structure SpurTable (q : Tray) (i τ c cut p M R₀ : ℕ) (μ : ℚ) (b : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ b j m
  price : ∀ j k m : ℕ, j ≤ k → k ≤ limit q i → c*(k-j) < τ*(m+1) →
    let r := q.sizes i (spurPivotCap q i (k+1)) j
    r 1 < p ∧ PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m < R₀ then b j m else 0)
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def spurCovers (q : Tray) (lo hi τ₀ c₀ cut p M h i j m v : ℕ) : Prop :=
  ∃ i₀ j₀ m₀ δ l u K : ℕ, i₀ ≤ i ∧ j₀ ≤ j ∧ m₀ ≤ m ∧
    (j+2*shift τ₀ c₀ m+2 ≤ δ ∨ limit q i₀-j₀ ≤ δ) ∧
    let d := jetCap q i₀ j₀ δ
    let e := tagCap q.B lo hi i₀ (reach q i₀ j₀ δ)
    Stamp d e (cut+m₀+1) M p h l u K ∧ units d e l ≤ v

theorem spurOfCells (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hc₀ : 0 < c₀) (hc : 0 < c) (ht : τ*c₀ ≤ τ₀*c)
    (hm : 0 ≤ μ) (hr : μ ≤ rate p h) (b : ℕ → ℕ → ℕ)
    (hcell : ∀ j ≤ limit q i, ∀ m, spurCovers q lo hi τ₀ c₀ cut p M h i j m
      (if m < R₀ then b j m else 0)) :
    SpurTable q i τ c cut p (p*M) R₀ μ (fun j m => quoteUnits p (b j m)) := by
  refine ⟨fun _ _ _ _ => by unfold quoteUnits;positivity,?_⟩
  intro j k m hj hk hcost
  obtain ⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩ := hcell j (hj.trans hk) m
  have hs : spurPivotCap q i (k+1)-j ≤ δ := by
    rcases hδ with hδ|hδ
    · have := shift_le ht hc hc₀ hcost
      unfold spurPivotCap; omega
    · have hd : q.depth i ≤ q.depth i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
      have hw : q.room i ≤ q.room i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
      have hx : limit q i ≤ limit q i₀ := min_le_min hd (Nat.div_le_div_right hw)
      unfold spurPivotCap; omega
  obtain ⟨hA,hD,hE⟩ := sizes_le hl hu ha ha' hb hi₀ hj₀ (show spurPivotCap q i (k+1) ≤ limit q i by apply min_le_left) hs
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

end Iris71.Geo.Radial.Quintic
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
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j m n z r δ s e x h l b u v k : ℕ}
variable {I₀ : ℕ}
def spurPaysAt (a : Page) (q : Tray) (i j n v : ℕ) :=
  spurCovers q a.lo a.hi a.τ a.c a.cut p7000 a.M a.top i j n v

def spurPaid (a : Page) (q : Tray) (i j m v : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, (∑ k ∈ range a.length, b k) ≤ v ∧
    ∀ k, m ≤ k → a.spurPaysAt q i j k (if k < a.length then b k else 0)

theorem spurPaysAt.mono (h : a.spurPaysAt q i j n u) (hu : u ≤ v) : a.spurPaysAt q i j n v := by
  obtain ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩ := h
  exact ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩

theorem spurPaid.extend (h : a.spurPaid q i j (m+a.step) v) (hm : m+a.step ≤ a.length)
    (hs : ∀ k, m ≤ k → k < m+a.step → a.spurPaysAt q i j k u) :
    a.spurPaid q i j m (a.step*u+v) := by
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

def spurLeast (a : Page) (q : Tray) (i j : ℕ) :=
  sInf {v | a.spurPaid q i j 0 v ∨ reject ≤ v}

theorem spurLeast_paid (h : a.spurLeast q i j < reject) : a.spurPaid q i j 0 (a.spurLeast q i j) := by
  have hne : {v | a.spurPaid q i j 0 v ∨ reject ≤ v}.Nonempty := ⟨reject,Or.inr le_rfl⟩
  exact (show a.spurPaid q i j 0 (a.spurLeast q i j) ∨ reject ≤ a.spurLeast q i j from
    Nat.sInf_mem hne).resolve_right h.not_ge

def spurLine (a : Page) (q : Tray) (i : ℕ) := ∑ y ∈ range (a.cap i+1), a.spurLeast q i y

def spurAudit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.spurLine q x ≤ v

theorem spurAudit.afford (h : a.spurAudit 0 a.stop v) (hv : v < reject)
    (hq : a.Matches q) (hi : I₀ ≤ a.stop) :
    ∃ b : ℕ → ℕ → ℕ → ℕ, sumUnits q I₀ a.length b ≤ v ∧
      ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, a.spurPaysAt q i j m (if m < a.length then b i j m else 0) := by
  have hh : ∑ x ∈ range I₀, a.spurLine q x ≤ v := by
    refine le_trans ?_ (h.2 q hq)
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
  have paid (i : ℕ) (hi : i < I₀) (j : ℕ) (hj : j ≤ limit q i) :
      a.spurPaid q i j 0 (a.spurLeast q i j) := by
    rw [hq.max] at hj
    have hx : a.spurLine q i ≤ ∑ x ∈ range I₀, a.spurLine q x :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    have hy : a.spurLeast q i j ≤ a.spurLine q i :=
      single_le_sum (f:=a.spurLeast q i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact spurLeast_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
  unfold spurPaid at paid
  choose! b hb hc using paid
  refine ⟨b,?_,fun i hi j hj m => hc i hi j hj m (Nat.zero_le _)⟩
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  unfold spurLine
  rw [← hq.max]
  exact sum_le_sum fun j hj => hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem spurdoubleShift (t c m : ℕ) (hc : 0 < c) :
    2*shift t c m ≤ shift (2*t) c m := by
  unfold shift
  apply (Nat.le_div_iff_mul_le hc).mpr
  rw [Nat.mul_assoc,Nat.mul_assoc 2 t]
  have h := Nat.div_mul_le_self (t*(m+1)-1) c
  omega

theorem spurPivotSlot_paid (h : a.Matches q) (hj0 : 5*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (hm : m ≤ n) (hc : 0 < a.c)
    (hd' : shift (2*a.τ) a.c n ≤ δ ∨ a.spurPivotRadius s v u ≤ δ)
    (ht : (a.spurPivotSurface s v u).slot v 0 m δ l < reject) :
    a.spurPaysAt q i j n ((a.spurPivotSurface s v u).slot v 0 m δ l) := by
  let b := a.spurPivotSurface s v u
  let t := a.spurPivotRadius s v u
  let y := a.spurinitWidth s v u
  let x := max (a.D-s-4*v) y
  let g := y+δ
  let D := x+4*g
  let E := a.B+a.hi*(g-v)-a.lo*(v-g)
  have heq : b.slot v 0 m δ l =
      if b.stampTest D E (a.cut+m+1) l then units D E l else reject := by
    have hx : b.D-5*v-0=x := by unfold b spurPivotSurface x y;dsimp only;omega
    have hy : b.W-v-2*0=y := by unfold b spurPivotSurface y;dsimp only;omega
    rw [slot,hx,hy]
    rw [show min (y+(δ-0)) (x+2*δ) = g by unfold x g;omega]
    rfl
  change b.slot v 0 m δ l < reject at ht
  change a.spurPaysAt q i j n (b.slot v 0 m δ l)
  rw [heq] at ht ⊢
  have good : b.stampTest D E (a.cut+m+1) l = true := by
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  rw [ite_eq_left good]
  obtain ⟨Q,K,cert⟩ := stamp_ok (Nat.succ_pos _) good
  let r := j+2*shift a.τ a.c n+2
  refine ⟨i,j,m,r,l,Q,K,le_rfl,le_rfl,hm,Or.inl le_rfl,?_⟩
  have hh : reach q i j r + v ≤ g+i := by
    have hδ := spurdoubleShift a.τ a.c n hc
    have hp : min (a.spurfullWidth s v u) (a.W+v-2*s+(2*shift a.τ a.c n+2)) ≤ g := by
      unfold g y spurinitWidth
      unfold spurPivotRadius spurinitWidth at hd'
      omega
    apply le_trans _ (Nat.add_le_add_right hp _)
    unfold reach width
    rw [h.max]
    simp only [Tray.room,Tray.depth,h.five,h.linear,h.total,h.room,one_mul]
    have hsmall : min (a.cap i-j) r ≤ a.radius850 s v u :=
      (min_le_left _ _).trans (cap_diag850 hs hi hj)
    have hcut : min (a.cap i-j) r ≤ j+2*shift a.τ a.c n+2 :=
      min_le_right _ _
    unfold spurfullWidth
    dsimp only
    generalize min (a.cap i-j) r = e at hsmall hcut ⊢
    generalize a.radius850 s v u = f at hsmall ⊢
    generalize 2*shift a.τ a.c n = d at hcut ⊢
    clear * - hj0 hs hi hj hsmall hcut
    omega
  have hd : jetCap q i j r ≤ D := by
    unfold jetCap D x
    simp only [Tray.depth,h.five,h.total]
    omega
  have he : tagCap q.B a.lo a.hi i (reach q i j r) ≤ E := by
    rw [tagCap,h.tags]
    unfold E
    have h₁ := Nat.mul_le_mul_left a.hi (show reach q i j r-i ≤ g-v by omega)
    have h₂ := Nat.mul_le_mul_left a.lo (show v-g ≤ i-reach q i j r by omega)
    omega
  exact shrink850 hd he cert

theorem spurPivotScan_paid (h : a.Matches q) (hj0 : 5*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step) (hc : 0 < a.c)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : (a.spurPivotSurface s v u).scanD850 v 0 (a.spurPivotRadius s v u) f m z prior < reject) :
    a.spurPaid q i j m ((a.spurPivotSurface s v u).scanD850 v 0 (a.spurPivotRadius s v u) f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scanD850] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let b := a.spurPivotSurface s v u
    let t := a.spurPivotRadius s v u
    let δ := min t ((2*a.τ*(m+a.step)-1)/a.c)
    rw [scanD850] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := spurPivotSlot_paid h hj0 hs hi hj hk hc (Or.inr le_rfl) ht
      have he : b.slot v 0 m t 0 = 0 := by
        change b.slot v 0 m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      change a.spurPaysAt q i j k (b.slot v 0 m t 0) at hy
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      change a.step*b.slot v 0 m δ (z%2048) +
        b.scanD850 v 0 t f (m+a.step) (advance z prior) (z%2048) < reject at ht
      have ht₀ : b.slot v 0 m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine spurPaid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine spurPivotSlot_paid h hj0 hs hi hj hk hc ?_ ht₀
      have hh : shift (2*a.τ) a.c k ≤ (2*a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left (2*a.τ) hk') _)
      change shift (2*a.τ) a.c k ≤ δ ∨ t ≤ δ
      omega

theorem spurLeastD850 (h : a.Matches q) (hj0 : 5*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step) (hc : 0 < a.c) (z : ℕ) :
    a.spurLeast q i j ≤ a.spurPointD850 s v u z := by
  rw [spurPointD850, evalD850_eq (a.spurPivotSurface s v u) (show 0 < (a.spurPivotSurface s v u).c from hc)]
  apply Nat.sInf_le
  by_cases hn : (a.spurPivotSurface s v u).scanD850 v 0 (a.spurPivotRadius s v u) 144 0 z 0 < reject
  · exact Or.inl (spurPivotScan_paid h hj0 hs hi hj ha hc 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

def spurLineD850 (a : Page) (q : Tray) (s : ℕ) :=
  ∑ j ∈ Ico (a.low850 s) (a.high850 s (s+1)), a.spurLeast q (s-j) j

theorem spurReindex850 (a : Page) (q : Tray)
    (ht : a.stop ≤ min (a.D/5) a.W + 1) :
    ∑ i ∈ Ico 0 a.stop, a.spurLine q i = ∑ s ∈ Ico 0 a.maxD850, a.spurLineD850 q s := by
  unfold spurLine spurLineD850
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

def spurDiagAudit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.spurLineD850 q x ≤ v

theorem spurDiagAudit.append (h : a.spurDiagAudit i j u) (h' : a.spurDiagAudit j k v) :
    a.spurDiagAudit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem spurDiagAudit.done (h : a.spurDiagAudit 0 j u)
    (ok : a.stop ≤ min (a.D/5) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
    a.spurAudit 0 a.stop v := by
  refine ⟨Nat.zero_le _,fun q hm => ?_⟩
  rw [spurReindex850 a q ok.1,← ok.2.1]
  exact (h.2 q hm).trans ok.2.2

theorem spurRowT101_ok (hm : a.Matches q) (ha : 0 < a.step) (hc : 0 < a.c)
    (hs : s ≤ e) (w : List (ℕ × ℕ))
    (hr : a.spurRowT101 s e (a.high850 s e) l w < reject) :
    ∑ x ∈ Ico s e, ∑ j ∈ Ico (max l (a.low850 x)) (a.high850 x (x+1)), a.spurLeast q (x-j) j ≤
      a.spurRowT101 s e (a.high850 s e) l w := by
  induction w generalizing l with
  | nil =>
    rw [spurRowT101] at hr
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
    rw [spurRowT101] at hr ⊢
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
    change ∑ j ∈ Ico lns hnx, a.spurLeast q (x-j) j ≤ _
    by_cases hL : hnx ≤ lns
    · rw [Ico_eq_empty_of_le hL,sum_empty]
      exact Nat.zero_le _
    have hLY : lns ≤ yn := max_le_max_right _ hb
    rw [← sum_Ico_consecutive _ (show lns ≤ min yn hnx by omega) (min_le_right _ _)]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico lns (min yn hnx), a.spurPointD850 s (s+1-b) l z := by
          apply sum_le_sum
          intro j hj
          simp only [mem_Ico,lns,yn,hnx,low850,high850] at hj
          exact spurLeastD850 hm (by omega) (by omega) (by omega) (by omega) ha hc z
        _ ≤ _ := by
          rw [sum_const,Nat.card_Ico,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by unfold lns yn hnx high850;omega)
    · by_cases hy : yn ≤ hnx
      · rw [min_eq_left hy]
      rw [min_eq_right (le_of_not_ge hy),Ico_self,sum_empty]
      exact Nat.zero_le _

theorem spurGatherT101 (w : List (ℕ × ℕ))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s < e ∧ v < reject ∧
      a.spurRowT101 s e (a.high850 s e) (a.low850 s) w ≤ v) : a.spurDiagAudit s e v := by
  obtain ⟨ha,hc,hs,hv,hw⟩ := cert
  refine ⟨hs.le,fun q hm => le_trans ?_ hw⟩
  refine le_trans ?_ (spurRowT101_ok hm ha hc hs.le w (hw.trans_lt hv))
  apply sum_le_sum
  intro x hx
  rw [mem_Ico] at hx
  have he : a.low850 s ≤ a.low850 x := by unfold low850;omega
  rw [max_eq_right he]
  exact le_rfl

theorem spurPackT101_ok (ds : ℕ) (xs : List (List (ℕ × ℕ)))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧
      a.spurPackT101 e ds s xs ≤ v) : a.spurDiagAudit s e v := by
  induction xs generalizing s v with
  | nil =>
    obtain ⟨_,_,hs,_,hv,hw⟩ := cert
    rw [spurPackT101] at hw
    split at hw
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le (by omega),sum_empty];exact Nat.zero_le _⟩
    exact False.elim ((not_lt_of_ge hw) hv)
  | cons w ws ih =>
    obtain ⟨ha,hc,hs,hd,hv,hw⟩ := cert
    by_cases he : e ≤ s
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le he,sum_empty];exact Nat.zero_le _⟩
    rw [spurPackT101] at hw
    let t := min (s+ds) e
    let b := a.spurRowT101 s t (a.high850 s t) (a.low850 s) w
    let u := a.spurPackT101 e ds t ws
    change b+u ≤ v at hw
    have hb : a.spurDiagAudit s t b :=
      spurGatherT101 w ⟨ha,hc,by unfold t;omega,by omega,le_rfl⟩
    have hu : a.spurDiagAudit t e u :=
      ih ⟨ha,hc,min_le_right _ _,hd,by omega,le_rfl⟩
    exact ⟨hs,fun q hq => ((hb.append hu).2 q hq).trans hw⟩

theorem spurDiagStamped.audit (h : a.spurDiagStamped s e v) : a.spurDiagAudit s e v := by
  induction h with
  | spurPackT101 ds xs cert => exact spurPackT101_ok ds xs cert
  | append _ _ hl hr => exact hl.append hr

end Iris71.Geo.Radial.Quintic.Page
end
end

section
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
variable {a : Page} {i j v : ℕ}
theorem spurDStamp.audit (h : a.spurDStamp i j v) : a.spurAudit i j v := by
  cases h with
  | diag hd ok => exact hd.audit.done ok
end Iris71.Geo.Radial.Quintic.Page
end
end
