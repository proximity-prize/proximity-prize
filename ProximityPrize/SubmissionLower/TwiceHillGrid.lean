import ProximityPrize.SubmissionLower.TwiceHillOrder
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
def Ticket.validHill (r : Ticket) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Hill.Site g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    planeX F = r.x → planeY F = r.y →
    r.al ≤ planeA F → planeA F ≤ r.ah → r.bl ≤ planeB F → planeB F ≤ r.bh →
    0 ≤ N → N ≤ 251 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 342500*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 402820*(2130706433*planeB F+30100)) →
    N ≤ val r.rate
def Book.validHill (b : Book) (lo hi : ℕ) : Prop := ∀ i < b.size, (b.row i).validHill lo hi
end Radial
end Iris71.Geo
/- IrisAxisCue -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
structure Cue where
  A : ℕ
  B : ℕ
  μ : ℕ
  α : ℕ
  β : ℕ
  c : ℕ
  t : ℕ
  step : ℕ
  num : ℕ
  alt : Bool := false
def scale12 : ℕ := 1000000000000
def capL (hi : ℕ) := (9939+hi)*1000*scale12/(129*p7000)+1
def cap134 (hi : ℕ) := (9939+hi)*1000*scale12/(134*p7000)+1
def Cue.slope (u : Cue) (hi : ℕ) := if u.alt then cap134 hi else capL hi
def capE (lo : ℕ) := (47313+lo)*scale12/(3*lo)+1
def Cue.tangent (u : Cue) (lo hi : ℕ) : Tangent :=
  ⟨u.μ,rat scale12 u.α,rat scale12 u.β,rat scale12 (u.slope hi),
    rat scale12 u.c,rat scale12 u.t,rat scale12 (capE lo)⟩
def Cue.box (u : Cue) (r : Ticket) (a b : ℕ) : Tray := ⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  decide (961 ≤ lo ∧ hi ≤ 5414 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧
    0 < u.A ∧ 0 < u.B ∧ 0 < u.β ∧ 6*r.y*r.ah < p7000 ∧
    r.ah * (r.y*u.A+28892+(2*r.y-1)*14446) < p7000 ∧ r.bh*u.B < p7000)
def Cue.cubic (u : Cue) (hi : ℕ) : Bool :=
  let lead := u.μ*u.β-scale12
  decide (scale12 ≤ u.μ*u.β ∧
    1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
      1000*(2*lead*u.t*p7000+u.μ*(u.slope hi)*u.β*p7000+u.α*scale12*p7000) ∧
    1000*(lead*u.t^2+4*(u.slope hi)*scale12^2) ≤ 8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
    u.c*u.t^2 ≤ 4*(u.slope hi)*u.α*scale12 ∧
    89*scale12^2 ≤ 40*lead*(u.α+u.slope hi) ∧
    u.β ≤ p7000*(u.α+u.slope hi) ∧
    (u.alt = true → u.slope hi ≤ u.α ∧
       10000001*scale12^2 ≤ 4000000*lead*(u.α+u.slope hi)))
def Cue.fees (u : Cue) (r : Ticket) (hi : ℕ) : Bool :=
  let d := badDegree r.x r.y
  let k := badHeight r.y r.ah r.bh
  let v := scale12-(capL hi)*d
  decide ((capL hi)*d < scale12 ∧
    ((4*scale12^2+5*scale12*v)*d+v^2)*k + (d+u.μ*p7000*r.bh)*v^2
      ≤ r.rate*10000000*v^2)
def Cue.pre (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  u.basic r lo hi && u.cubic hi && u.fees r hi
def Covered (r : Ticket) (a b : ℕ) : Prop := r.al ≤ a ∧ a ≤ r.ah ∧ r.bl ≤ b ∧ b ≤ r.bh
def Coherent (u : Cue) (r : Ticket) (lo hi : ℕ) : Prop :=
  961 ≤ lo ∧ hi ≤ 5414 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧ 0 < u.A ∧ 0 < u.B ∧
  ∀ a b h, Covered r a b → lo ≤ h → h ≤ hi →
    Fits (u.tangent lo hi) (u.box r a b) h ∧ a*u.A < p7000 ∧ 6*r.y*a < p7000 ∧
    (let d : ℚ := badDegree r.x r.y
     let k : ℚ := badHeight r.y a b
     let t := u.tangent lo hi
     rat scale12 (capL hi)*d < 1 ∧
     t.μ*p7000*b + ((cost (rat scale12 (capL hi)*d)*d+1)*k+d) ≤ Dual.val r.rate*Census.scale)
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def Shelf (d w : ℕ) :=
  Σ z : Fin d, Σ v : Fin (min (d-z.val) (w-2*z.val)), Fin (d-z.val-v.val)
instance (d w : ℕ) : Fintype (Shelf d w) := by unfold Shelf; infer_instance
def triRow (d w : ℕ) := ∑ v ∈ range (min d w), (d-v)
def jets (d w : ℕ) := ∑ z ∈ range d, triRow (d-z) (w-2*z)
theorem shelf_card (d w : ℕ) : Fintype.card (Shelf d w) = jets d w := by
  unfold Shelf jets triRow
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun z => ∑ v : Fin (min (d-z) (w-2*z)), (d-z-v.val))]
  apply sum_congr rfl
  intro z _
  rw [Fin.sum_univ_eq_sum_range (fun v => d-z-v)]
theorem triRow_formula (d w : ℕ) :
    2*triRow d w = min d w * (2*d+1-min d w) := by
  set n := min d w
  have hh : triRow d w + ∑ v ∈ range n, v = n*d := by
    unfold triRow;rw [← sum_add_distrib]
    trans ∑ _ ∈ range n, d
    · exact sum_congr rfl fun v hv => Nat.sub_add_cancel
        ((mem_range.mp hv).le.trans (min_le_left _ _))
    simp
  by_cases hn : n = 0
  · simp [triRow,← show n = min d w from rfl,hn]
  have he := sum_range_id_mul_two n
  have hx : 2*d+1-min d w+(n-1)=2*d := by omega
  change 2*triRow d w = n*(2*d+1-min d w)
  have : 2*triRow d w + n*(n-1) = n*(2*d+1-min d w)+n*(n-1) := by
    rw [← mul_add,hx,← he];nlinarith
  exact Nat.add_right_cancel this
theorem jets_next (d w : ℕ) :
    jets (d+1) w = triRow (d+1) w + jets d (w-2) := by
  unfold jets
  rw [sum_range_succ',add_comm]
  simp only [Nat.sub_zero,Nat.mul_zero]
  congr 1
  exact sum_congr rfl fun z _ => by
    rw [show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three (d : ℕ) := d*(d+1)*(d+2)
def jets6 (d w : ℕ) :=
  if 2*d ≤ w then three d
  else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem three_step (n : ℕ) : three n = three (n-1)+3*n*(n+1) := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel];unfold three;ring
def triBody (d w : ℕ) := 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem body_step (d w : ℕ) : triBody (d+1) w =
    triBody d (w-2)+3*w*(2*(d+1)+1-w) := by
  unfold triBody
  by_cases h : w ≤ 1
  · interval_cases w <;> simp <;> ring
  obtain ⟨u,hu⟩ : ∃ u, (w+1)/2=u+1 := ⟨(w+1)/2-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, (w+2)/2=v+1 := ⟨(w+2)/2-1,by omega⟩
  rw [hu,hv,show (w-2+1)/2=u by omega, show (w-2+2)/2=v by omega,
    show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
  ring
theorem jets6_formula (d w : ℕ) : jets6 d w = 6*jets d w := by
  induction d generalizing w with
  | zero => simp [jets6,three,jets]
  | succ d ih =>
    rw [jets_next,Nat.mul_add,show 6*triRow (d+1) w = 3*(2*triRow (d+1) w) by ring,
      triRow_formula,← ih]
    unfold jets6
    by_cases h : 2*(d+1) ≤ w
    · rw [ite_eq_left h,ite_eq_left (show 2*d ≤ w-2 by omega),min_eq_left (by omega),
        show 2*(d+1)+1-(d+1)=d+2 by omega]
      unfold three;ring
    rw [ite_eq_right h]
    by_cases hd : d = 0
    · subst d; interval_cases w <;> decide
    rw [ite_eq_right (show ¬2*d ≤ w-2 by omega)]
    change triBody (d+1) w + three _ = _ + (triBody d (w-2)+three _)
    rw [body_step]
    by_cases hw : w ≤ d+1
    · rw [min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
      ring
    rw [min_eq_left (by omega)]
    obtain ⟨r,hr⟩ : ∃ r, w=d+r+2 := ⟨w-2-d,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, d=r+t := ⟨d-r,by omega⟩
    rw [show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,three_step r,
      show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
    ring
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialMass -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def rawMass (x y A B i j : ℕ) :=
  jets6 (88022-x*i-j) (28893-y*i-2*j) * (A-i)*(B-i)
def mass (q : Tray) (i j : ℕ) : ℚ := rawMass q.x q.y q.A q.B i j
def ShelfBox (q : Tray) (i j : ℕ) :=
  Shelf (88022-q.x*i-j) (28893-q.y*i-2*j) × Fin (q.a*(q.A-i)) × Fin (q.b*(q.B-i))
instance (q : Tray) (i j : ℕ) : Fintype (ShelfBox q i j) := by
  unfold ShelfBox; infer_instance
def toShelf (q : Tray) (i j : ℕ) (e : ↥({e | allowed q i j e} : Set Vector5)) : ShelfBox q i j := by
  have h : allowed q i j e.val := e.property
  unfold allowed at h
  refine ⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
    ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
  · rw [Nat.mul_sub];omega
  rw [Nat.mul_sub];omega
def ofShelf (q : Tray) (i j : ℕ) (z : ShelfBox q i j) : ↥({e | allowed q i j e} : Set Vector5) := by
  rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
  change u+v+w+q.x*i+j ≤ 88021 ∧ v+2*w+q.y*i+2*j ≤ 28892 ∧
    a+q.a*i < q.a*q.A ∧ b+q.b*i < q.b*q.B
  rw [Nat.mul_sub] at ha hb
  dsimp only at hv hu
  omega
def shelfEquiv (q : Tray) (i j : ℕ) :
    ↥({e | allowed q i j e} : Set Vector5) ≃ ShelfBox q i j where
  toFun := toShelf q i j
  invFun := ofShelf q i j
  left_inv := by
    intro e
    apply Subtype.ext
    ext k
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    rfl
theorem bin_six (q : Tray) (i j : ℕ) :
    6*finrank Ω (bin q i j) = rawMass q.x q.y q.A q.B i j*q.a*q.b := by
  let := Fintype.ofEquiv _ (shelfEquiv q i j).symm
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
    Fintype.card_congr (shelfEquiv q i j)]
  unfold ShelfBox
  rw [Fintype.card_prod,shelf_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,rawMass,jets6_formula]
  ring
theorem mass_six (q : Tray) (i j : ℕ) :
    6*(finrank Ω (bin q i j):ℚ) = mass q i j*q.a*q.b := by
  unfold mass
  exact_mod_cast bin_six q i j
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialGrid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {k l : ℕ}
def first (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m (i+1) j
def second (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m i (j+1)
def cellMass (m : ℕ → ℕ → ℚ) (i j : ℕ) := first m i j - first m i (j+1)
structure Grid (m : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ m i j
  anti : ∀ {i j k l}, i ≤ k → j ≤ l → m k l ≤ m i j
  horizontal : ∀ {i j k l}, i ≤ k → j ≤ l → first m k l ≤ first m i j
  vertical : ∀ {i j k l}, i ≤ k → j ≤ l → second m k l ≤ second m i j
theorem bin_anti (q : Tray) (hi : i ≤ k) (hj : j ≤ l) : bin q k l ≤ bin q i j := by
  intro Q hQ
  refine mem_bin.mpr ?_
  intro e he
  obtain ⟨hx,hy,ha,hb⟩ := mem_bin.mp hQ _ he
  have hx' := Nat.mul_le_mul_left q.x hi
  have hy' := Nat.mul_le_mul_left q.y hi
  have ha' := Nat.mul_le_mul_left q.a hi
  have hb' := Nat.mul_le_mul_left q.b hi
  unfold allowed
  omega
theorem bin_next :
    MvPolynomial.X 2 * Q ∈ bin q i j ↔ Q ∈ bin q i (j+1) := by
  rw [mem_bin,mem_bin,support_X_mul,forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  change allowed q i j (Finsupp.single 2 1 + e) ↔ _
  simp [allowed]
  omega
theorem strip_rank {U V U' V' : System} [Module.Finite Ω U] [Module.Finite Ω V]
    [Module.Finite Ω U'] [Module.Finite Ω V']
    (hf : F ≠ 0) (h : V ≤ U) (hu : ∀ Q, F*Q ∈ U ↔ Q ∈ U')
    (hv : ∀ Q, F*Q ∈ V ↔ Q ∈ V') :
    finrank Ω V + finrank Ω U' ≤ finrank Ω U + finrank Ω V' := by
  have he : V ⊓ times F U' = times F V' := by
    ext Q
    constructor
    · rintro ⟨hv',R',_,rfl⟩
      exact ⟨_,(hv R').mp hv',rfl⟩
    rintro ⟨R',hR,rfl⟩
    have hp := (hv R').mpr hR
    exact ⟨hp,_,(hu R').mp (h hp),rfl⟩
  have hl : V ⊔ times F U' ≤ U := by
    refine sup_le h ?_
    rintro _ ⟨R',hR,rfl⟩
    exact (hu R').mpr hR
  have hh := Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
  rw [he,rank_times hf,rank_times hf] at hh
  exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem mass_add {s t : ℕ} (ha : 0 < q.a) (hb : 0 < q.b)
    (hr : finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
      finrank Ω (bin q s t)+finrank Ω (bin q A B)) :
    mass q i j+mass q k l ≤ mass q s t+mass q A B := by
  apply le_of_mul_le_mul_right _ (show 0 < (q.b:ℚ) by exact_mod_cast hb)
  apply le_of_mul_le_mul_right _ (show 0 < (q.a:ℚ) by exact_mod_cast ha)
  rw [mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
  simp only [add_mul,← mass_six,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem mass_grid (p : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F) :
    Grid (mass (tray F A B)) := by
  let q := tray F A B
  have sub_le_sub_iff_add_le_add (a b c d : ℚ) : a-b ≤ c-d ↔ a+d ≤ c+b := by
    constructor <;> intro <;> linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i j k l hi hj
    exact le_of_add_le_add_right (mass_add (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
      (Nat.add_le_add_right (Submodule.finrank_mono (bin_anti q hi hj)) _))
  · intro i j k l hi hj
    rw [first,first,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank p.prime.ne_zero (bin_anti q hi hj)
      (fun _ => mul_bin p) (fun _ => mul_bin p))
  · intro i j k l hi hj
    rw [second,second,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank (X_ne_zero 2) (bin_anti q hi hj)
      (fun _ => bin_next) (fun _ => bin_next))
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
abbrev Form := ℕ → ℕ → ℚ
variable {m W : Form} {k t : ℕ}
theorem grid_zero_at (q : Tray) (h : q.x*i+j ≥ 88022 ∨ q.y*i+2*j ≥ 28893 ∨
    q.A ≤ i ∨ q.B ≤ i) : mass q i j = 0 := by
  unfold mass rawMass
  rcases h with h|h|h|h
  · rw [show 88022-q.x*i-j = 0 by omega];simp [jets6,three]
  · rw [show 28893-q.y*i-2*j = 0 by omega]
    generalize 88022-q.x*i-j = l
    cases l <;> simp [jets6,three]
  · simp [Nat.sub_eq_zero_of_le h]
  simp [Nat.sub_eq_zero_of_le h]
theorem last_column (q : Tray) (i : ℕ) (hj : 14447 ≤ j) : first (mass q) i j = 0 := by
  have hf (l : ℕ) : mass q l j = 0 := grid_zero_at _ (Or.inr (Or.inl (by omega)))
  rw [first,hf,hf,sub_zero]
theorem Grid.cell_nonneg (h : Grid m) (i j : ℕ) : 0 ≤ cellMass m i j :=
  sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem sum_backward (f : ℕ → ℚ) (k t : ℕ) :
    ∑ j ∈ range t, (f (k+j) - f (k+j+1)) = f k-f (k+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def paid (m W : Form) (n i : ℕ) :=
  ∑ j ∈ range 14447, if (n+1:ℚ) ≤ W i j then cellMass m i j else 0
theorem paid_le (hg : Grid (mass q)) (hw : Monotone (W i))
    (hk : k = 14447 ∨ (n+1:ℚ) ≤ W i k) : first (mass q) i k ≤ paid (mass q) W n i := by
  have hp (j : ℕ) : 0 ≤ if (n+1:ℚ) ≤ W i j then cellMass (mass q) i j else 0 :=
    ite_nonneg (hg.cell_nonneg ..) le_rfl
  by_cases hl : 14447 ≤ k
  · rw [last_column q i hl]
    exact sum_nonneg (fun j _ => hp j)
  have hk' := hk.resolve_left (fun h => hl h.ge)
  have he : 14447 = k + (14447-k) := (Nat.add_sub_of_le (by omega)).symm
  unfold paid
  rw [he,sum_range_add]
  apply le_add_of_nonneg_of_le (sum_nonneg fun j _ => hp j)
  trans ∑ j ∈ range (14447-k), cellMass (mass q) i (k+j)
  · unfold cellMass
    rw [sum_backward,←he,last_column q i le_rfl,sub_zero]
  apply sum_le_sum
  intro j _
  rw [ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem steps_le {t : ℕ} {c w : ℚ} (hc : 0 ≤ c) (hw : 0 ≤ w) :
    (∑ n ∈ range t, if (n+1:ℚ) ≤ w then c else 0) ≤ w*c := by
  by_cases h : (t : ℚ) ≤ w
  · exact (sum_le_sum (s:=range t) (g:=fun _ => c)
      (fun _ _ => by split <;> first | exact le_rfl | exact hc)).trans (by
        rw [sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
  cases t with
  | zero => simp;exact mul_nonneg hw hc
  | succ t =>
    rw [sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ) ≤ w by simpa using h),add_zero]
    exact steps_le hc hw
def mean (m W : Form) (k : ℕ) := ∑ i ∈ range k, ∑ j ∈ range 14447, W i j * cellMass m i j
theorem payments (hg : Grid m) (hw : ∀ i < k, ∀ j, 0 ≤ W i j) :
    (∑ n ∈ range t, ∑ i ∈ range k, paid m W n i) ≤ mean m W k := by
  unfold paid mean
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  exact sum_le_sum fun j _ => steps_le (hg.cell_nonneg ..) (hw _ (mem_range.mp hi) _)
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialAverage -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Placed (m : Form) (n : ℕ) : Prop extends Grid m where
  right : ∀ i j, n ≤ i → m i j = 0
  top : ∀ i j, 14447 ≤ j → m i j = 0
def flag (a b : ℕ) : Form := fun i j => if a ≤ i ∧ b ≤ j then 1 else 0
theorem sum_tail (f : ℕ → ℚ) (a n : ℕ) (ht : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ range n, (if a ≤ i then f i-f (i+1) else 0) = f a := by
  by_cases h : a ≤ n
  · rw [← Nat.add_sub_of_le h,sum_range_add]
    have hl : ∑ i ∈ range a, (if a ≤ i then f i-f (i+1) else 0) = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right (mem_range.mp hi).not_ge
    rw [hl,zero_add,←sub_zero (f a)]
    trans ∑ i ∈ range (n-a), (f (a+i)-f (a+i+1))
    · exact sum_congr rfl fun i _ => ite_eq_left (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h,ht n le_rfl]
  rw [ht _ (le_of_not_ge h)]
  exact sum_eq_zero fun i hi => ite_eq_right (fun hx => h (hx.trans (mem_range.mp hi).le))
theorem Placed.flag_sum (p : Placed m n) (a b : ℕ) : mean m (flag a b) n = m a b := by
  unfold mean
  rw [← sum_tail (fun i => m i b) a n (fun i => p.right i b)]
  apply sum_congr rfl
  intro i _
  by_cases h : a ≤ i
  · rw [ite_eq_left h]
    change _ = first m i b
    rw [← sum_tail (first m i) b 14447 (fun j hj => by rw [first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
    apply sum_congr rfl
    intro j _
    simp [flag,h,cellMass,ite_mul]
  simp [flag,h]
theorem Grid.mean_le (p : Grid m) (h : ∀ i < n, ∀ j < 14447, W i j ≤ V i j) :
    mean m W n ≤ mean m V n := by
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.cell_nonneg i j)
theorem mean_add (m W V : Form) (n : ℕ) :
    mean m (fun i j => W i j + V i j) n = mean m W n + mean m V n := by
  simp only [mean,add_mul,sum_add_distrib]
theorem mean_mul (m W : Form) (c : ℚ) (n : ℕ) :
    mean m (fun i j => c * W i j) n = c * mean m W n := by
  simp only [mean,mul_assoc,Finset.mul_sum]
theorem mean_series (m : Form) (f : ℕ → Form) (k n : ℕ) :
    mean m (fun i j => ∑ a ∈ range k, f a i j) n = ∑ a ∈ range k, mean m (f a) n := by
  induction k with
  | zero => simp [mean]
  | succ k ih =>
    simp only [sum_range_succ]
    rw [mean_add,ih]
def series (n : ℕ) (f : ℕ → ℚ) := ∑ i ∈ range n, f (i+1)
theorem tally (i n : ℕ) (hi : i ≤ n) :
    ∑ j ∈ range n, (if j+1 ≤ i then (1:ℚ) else 0) = i := by
  rw [← Nat.add_sub_of_le hi,sum_range_add]
  have h : ∑ j ∈ range i, (if j+1 ≤ i then (1:ℚ) else 0) = ∑ _ ∈ range i, (1:ℚ) :=
    sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  rw [h,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply add_eq_left.mpr
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialColumn -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
def squareSum (n : ℕ) := n*(n-1)*(2*n-1)
def column (A B j : ℕ) := A*B*73576*squareSum (14447-j)
theorem squares6 (n : ℕ) : ∑ i ∈ range n, 6*(n-(i+1))^2 = squareSum n := by
  induction n with
  | zero => simp [squareSum]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    cases n with
    | zero => rfl
    | succ n =>
      unfold squareSum
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
        show 2*(n+1)-1=2*n+1 by omega]
      ring
theorem initial_jets (j : ℕ) :
    jets6 (88022-j) (28893-2*j) = 6*(14447-j)^2*73576 := by
  by_cases h : j ≤ 14446
  · rw [jets6,ite_eq_right (by omega),show (28893-2*j+1)/2=14447-j by omega,
      show (28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
      show 28893-2*j-(88022-j)-1=0 by omega]
    unfold three;ring
  rw [show 28893-2*j=0 by omega,show 14447-j=0 by omega]
  cases 88022-j <;> simp [jets6,three]
theorem first_mass (q : Tray) :
    mass q 0 0 = 6*(q.A:ℚ)*q.B*15356474362984 := by
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero]
  rw [show jets6 88022 28893 = 6*15356474362984 by decide]
  push_cast
  ring
theorem first_column (q : Tray) (k : ℕ) :
    series (14447-k) (fun j => mass q 0 (k+j)) = column q.A q.B k := by
  unfold series column
  rw [← squares6,Finset.mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero,initial_jets]
  simp only [← Nat.sub_sub]
  push_cast
  ring
theorem first_full (q : Tray) : series 14447 (mass q 0) = column q.A q.B 0 := by
  simpa only [Nat.sub_zero,Nat.zero_add] using first_column q 0
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialRoof -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Roof where
  c : ℚ
  u : ℚ
  v : ℚ
  t : ℚ
  z : ℚ
  y : ℕ
def Roof.tail (r : Roof) (i j : ℕ) :=
  max (0:ℚ) (r.t*j - r.z*(28892-r.y*(i:ℚ)))
def Roof.value (r : Roof) (i j : ℕ) := r.c + r.u*i + r.v*j + r.tail i j
structure Stable (r : Roof) (n : ℕ) : Prop where
  c : 0 ≤ r.c
  endPt : 0 ≤ r.c+r.u*n
  v : 0 ≤ r.v
  t : 0 ≤ r.t
  z : 0 ≤ r.z
def Stops (r : Roof) (L : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i ≤ n, L i = 0 ∨ r.t*(L i) ≤ r.z*(28892-r.y*(i:ℚ))
variable {r : Roof} {L : ℕ → ℕ}
theorem Stable.mono (p : Stable r n) (i : ℕ) : Monotone (r.value i) := by
  intro a b h
  have hh : (a:ℚ) ≤ b := by exact_mod_cast h
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
    (max_le_max le_rfl (sub_le_sub_left_or_right (mul_le_mul_of_nonneg_left hh p.t)))
  where sub_le_sub_left_or_right {a b c : ℚ} (h : a ≤ b) : a-c ≤ b-c := by linarith
theorem Stable.nonneg (p : Stable r n) (hi : i ≤ n) (j : ℕ) : 0 ≤ r.value i j := by
  refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
  rcases le_total 0 r.u with h|h
  · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
  exact p.endPt.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.baseline (p : Stable r n) (h : Stops r L n) (hj : j ≤ 14447) :
    r.tail 0 j ≤ r.t * (∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) := by
  have he : ∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j = ((j-L 0:ℕ):ℚ) := by
    rw [← tally (j-L 0) (14447-L 0) (by omega)]
    apply sum_congr rfl
    intro b _
    have hb : L 0+(b+1) ≤ j ↔ b+1 ≤ j-L 0 := by omega
    simp [flag,hb]
  rw [he,Roof.tail,Nat.cast_zero,mul_zero,sub_zero]
  apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
  have he' : r.t*L 0 ≤ r.z*28892 := by
    rcases h 0 (Nat.zero_le _) with hl|hl
    · rw [hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
    simpa using hl
  have hj' : (j:ℚ) ≤ L 0 + ((j-L 0:ℕ):ℚ) := by exact_mod_cast (show j ≤ L 0+(j-L 0) by omega)
  linarith only [he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance (p : Stable r n) (h : Stops r L n)
    (hi : i+1 ≤ n) (j : ℕ) :
    r.tail (i+1) j ≤ r.tail i j + r.z*r.y * flag (i+1) (L (i+1)) (i+1) j := by
  have hz := mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
  unfold Roof.tail flag
  split
  next =>
    rw [mul_one,Nat.cast_add,Nat.cast_one]
    apply max_le (add_nonneg (le_max_left ..) hz)
    linarith only [le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
  next hh =>
    rw [mul_zero,add_zero]
    have hl : j < L (i+1) := by omega
    have hd := (h (i+1) hi).resolve_left (by omega)
    have hm := mul_le_mul_of_nonneg_left (show (j:ℚ) ≤ L (i+1) by exact_mod_cast hl.le) p.t
    exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (j : ℕ) :
    r.tail i j ≤ r.tail 0 j + r.z*r.y*(∑ a ∈ range i, flag (a+1) (L (a+1)) i j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,mul_add,←add_assoc]
    refine (p.advance h hi j).trans (add_le_add ?_ le_rfl)
    have he : (∑ a ∈ range i, flag (a+1) (L (a+1)) (i+1) j) =
        ∑ a ∈ range i, flag (a+1) (L (a+1)) i j := by
      exact sum_congr rfl fun a ha => by
        have := mem_range.mp ha
        simp [flag,show a+1 ≤ i by omega,show a+1 ≤ i+1 by omega]
    rw [he]
    exact ih (by omega)
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {r : Roof} {L : ℕ → ℕ}
def counter (r : Roof) (n : ℕ) (L : ℕ → ℕ) : Form := fun i j =>
  r.c*flag 0 0 i j +
  r.u*(∑ a ∈ range n, flag (a+1) 0 i j) +
  r.v*(∑ b ∈ range 14447, flag 0 (b+1) i j) +
  (r.t*(∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) +
   r.z*r.y*(∑ a ∈ range n, flag (a+1) (L (a+1)) i j))
def ledger (r : Roof) (m : Form) (n : ℕ) (L : ℕ → ℕ) :=
  r.c*m 0 0 +
  r.u*series n (fun i => m i 0) +
  r.v*series 14447 (m 0) +
  (r.t*series (14447-L 0) (fun j => m 0 (L 0+j)) +
   r.z*r.y*series n (fun i => m i (L i)))
private theorem tally_column (i j m : ℕ) (hj : j ≤ m) :
    ∑ b ∈ range m, flag 0 (b+1) i j = j := by
  simpa only [flag, Nat.zero_le, true_and] using tally j m hj
theorem Stable.to_counter (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (hj : j ≤ 14447) : r.value i j ≤ counter r n L i j := by
  have he : ∑ a ∈ range n, flag (a+1) 0 i j = i := by
    simpa [flag] using tally _ _ hi
  have hf : ∑ b ∈ range 14447, flag 0 (b+1) i j = j := by
    exact tally_column i j _ hj
  unfold counter Roof.value
  rw [he,hf,show flag 0 0 i j = 1 by simp [flag],mul_one]
  refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.baseline h hj)
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _ => by simp [flag];split <;> norm_num
theorem flags_mean (p : Placed m n) (a b : ℕ → ℕ) (k : ℕ) :
    mean m (fun i j => ∑ t ∈ range k, flag (a t) (b t) i j) n =
    ∑ t ∈ range k, m (a t) (b t) := by
  rw [mean_series m (fun t => flag (a t) (b t))]
  exact sum_congr rfl (fun t _ => p.flag_sum ..)
theorem Stable.to_ledger (p : Stable r n) (h : Stops r L n)
    (g : Placed m n) : mean m r.value n ≤ ledger r m n L := by
  refine (g.mean_le (fun i hi j hj => p.to_counter h hi.le hj.le)).trans_eq ?_
  unfold counter ledger series
  simp only [mean_add,mean_mul,flags_mean g,g.flag_sum]
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisPitch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
def denRoof := 2*scale12^2
structure Pitch where
  c : ℕ
  u : ℕ
  v : ℕ
  t : ℕ
  z : ℕ
  y : ℕ
def Cue.pitch (u : Cue) (r : Ticket) (lo hi : ℕ) : Pitch :=
  let x := r.x
  let y := r.y
  let e := capE lo
  let d := 2*x*y-y^2
  let α := u.slope hi + u.α
  let z := e*(α*(d-x)+u.β*(2*y-1))
  let c := 2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
  let b := 2*e*(α*d+2*u.β*y)
  let v₀ := denRoof-2*e*(α*(2*x-y)+2*u.β)
  let v := max v₀ (2*z)
  ⟨c,b,v,1,0,y⟩
def Pitch.roof (d : Pitch) : Roof :=
  ⟨d.c,(denRoof:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def Pitch.stop (d : Pitch) (i : ℕ) := d.z*(28892-d.y*i)/d.t
def Pitch.good (d : Pitch) (q : Tray) (p k : ℕ) : Bool :=
  let n := p*k
  decide (0 < d.t ∧ 3 ≤ p ∧ p%2=1 ∧ d.u*n ≤ d.c+denRoof*n ∧
    (88022 ≤ q.x*n ∨ 28893 ≤ q.y*n ∨ q.A ≤ n ∨ q.B ≤ n))
def ink (q : Tray) : ℕ → ℕ → ℕ := rawMass q.x q.y q.A q.B
def flatUnits (q : Tray) (p l : ℕ) (up : Bool) : ℕ :=
  if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
  else 4*p*ink q (l+(p+1)/2) 0
def diagUnits (q : Tray) (p l a b : ℕ) : ℕ :=
  (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def Pitch.flat (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i => flatUnits q p (p*i) (decide (d.u ≤ denRoof))
def Pitch.diag (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i =>
    let l := p*i
    let j := d.stop (l+p)
    diagUnits q p l (if j = 0 then 0 else d.stop l-1) (j-1)
def wall (q : Tray) := 6*q.A*q.B*15356474362984
def Pitch.units (d : Pitch) (q : Tray) (p k : ℕ) :=
  4*d.c*wall q + denRoof*d.flat q p k +
  4*d.v*column q.A q.B 0 + 4*d.t*column q.A q.B (d.stop 0) +
  d.z*d.y*d.diag q p k - d.u*d.flat q p k
def costCheck (lo A B cap wall : ℕ) : Bool :=
  let w := 4*denRoof*88021*wall
  decide (3*100000000*lo*A*B*cap + w*(15178476300*A*B + 13067700*88021*lo*(A+B))
    < w*(57711357*lo*A*B))
def Cue.test (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  let q := u.box r r.al r.bl
  let d := u.pitch r lo hi
  u.pre r lo hi && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def easyCheck (r : Ticket) : Bool :=
  decide (251*Dual.unit ≤ r.rate) ||
  decide (r.x = 4 ∧ r.y = 1 ∧ r.bh ≤ 30 ∧
    342500*(2130706433*r.bh+30100) ≤ r.rate*10000000) ||
  decide (3 ≤ r.y ∧ 0 < tinyFee r.x r.y ∧
    402820*(2130706433*r.bh+30100) ≤ r.rate*10000000)
def checkBook (v : Book) (w : ℕ → Cue) (lo hi i : ℕ) : Bool :=
  let r := v.row i
  easyCheck r || (w i).test r lo hi
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialConvex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
def ConvexSeq (f : ℕ → ℚ) := Antitone (fun i => f i - f (i+1))
theorem ConvexSeq.lower (h : ConvexSeq f) (i j : ℕ) :
    f i + ((i:ℚ)-j)*(f i - f (i+1)) ≤ f j := by
  rcases le_total i j with h₁|h₁
  · have hh : ∑ s ∈ range (j-i), (f (i+s)-f (i+s+1)) ≤
        ∑ _ ∈ range (j-i), (f i-f (i+1)) :=
      sum_le_sum fun s _ => h (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
    linarith only [hh]
  have hh : ∑ _ ∈ range (i-j), (f i-f (i+1)) ≤
      ∑ s ∈ range (i-j), (f (j+s)-f (j+s+1)) :=
    sum_le_sum fun s hs => h (show j+s ≤ i from by have := mem_range.mp hs;omega)
  rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
  linarith only [hh]
theorem ConvexSeq.chord (h : ConvexSeq f) (ha : Antitone f) (hk : k ≤ p)
    (hh : ((p:ℚ)-k)*i + (k:ℚ)*j ≤ (p:ℚ)*l) :
    (p:ℚ)*f l ≤ ((p:ℚ)-k)*f i + (k:ℚ)*f j := by
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (h.lower l i) ht
  have h₂ := mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
  linarith only [h₁,h₂,h₃]
theorem Grid.xconvex (g : Grid m) (j : ℕ) : ConvexSeq (fun i => m i j) :=
  fun _ _ hi => g.horizontal hi le_rfl
theorem Grid.yconvex (g : Grid m) (i : ℕ) : ConvexSeq (m i) :=
  fun _ _ hj => g.vertical le_rfl hj
theorem Grid.cross (g : Grid m) (l p : ℕ) (h : b ≤ a) :
    0 ≤ m l b + m (l+p) a - m l a - m (l+p) b := by
  have hh : ∑ k ∈ range p, (m (l+k) a - m (l+k+1) a) ≤
      ∑ k ∈ range p, (m (l+k) b - m (l+k+1) b) :=
    sum_le_sum fun _ _ => g.horizontal le_rfl h
  rw [sum_backward (fun i => m i a),sum_backward (fun i => m i b)] at hh
  linarith only [hh]
theorem Grid.line_bound (g : Grid m) (l : ℕ) (hk : k ≤ p) (j : ℕ) :
    (p:ℚ)*m (l+k) j ≤ ((p:ℚ)-k)*m l j + (k:ℚ)*m (l+p) j := by
  apply (g.xconvex j).chord (fun i k hi => g.anti hi le_rfl) hk
  push_cast;exact le_of_eq (by ring)
theorem Grid.diagonal (g : Grid m) (hp : 0 < p) (hk : k ≤ p)
    (l : ℕ) (hab : b ≤ a) (hj : ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*j) :
    4*(p:ℚ)*m (l+k) j ≤ 4*((p:ℚ)-k)*m l a + 4*(k:ℚ)*m (l+p) b +
      p*(m l b + m (l+p) a - m l a - m (l+p) b) := by
  have h₁ := g.line_bound l hk j
  have h₂ (i : ℕ) := (g.yconvex i).chord (fun a b ha => g.anti le_rfl ha) hk hj
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have he := mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by exact_mod_cast hp)
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
    mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialPanel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
theorem sum_inc (p : ℕ) : 2*(∑ i ∈ range p, ((i+1:ℕ):ℚ)) = (p:ℚ)*(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih]
def segment (f : ℕ → ℚ) (l p : ℕ) := ∑ i ∈ range p, f (l+(i+1))
theorem segment_le (hp : 0 < p) {a b c : ℚ}
    (hs : ∀ k, 1 ≤ k → k ≤ p → 4*(p:ℚ)*f (l+k) ≤
        4*((p:ℚ)-k)*a + 4*(k:ℚ)*b + p*c) :
    4*segment f l p ≤ 2*(((p:ℚ)-1)*a + (p+1)*b) + p*c := by
  have h := sum_le_sum (s:=range p) fun i hi => hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
  simp only [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < p by exact_mod_cast hp)
  unfold segment
  linarith only [h,congrArg (· * a) (sum_inc p),congrArg (· * b) (sum_inc p)]
theorem flat_segment (g : Grid m) (hp : 0 < p) (l : ℕ) :
    4*segment (fun i => m i 0) l p ≤
      2*(((p:ℚ)-1)*m l 0 + (p+1)*m (l+p) 0) := by
  refine (segment_le (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
  intro k _ hk
  linarith only [g.line_bound l hk 0]
theorem low_segment (h : ConvexSeq f) (hp : p % 2 = 1) (l : ℕ) :
    4*p*f (l+(p+1)/2) ≤ 4*segment f l p := by
  let c := l+(p+1)/2
  have hs := sum_le_sum (s:=range p) fun i _ => h.lower c (l+(i+1))
  simp only [sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  have ht : (∑ i ∈ range p, ((l+(i+1):ℕ):ℚ)) = (p:ℚ)*c := by
    have he : 2*c=2*l+(p+1) := by unfold c;omega
    have he' : 2*(c:ℚ) = 2*l+(p+1) := by exact_mod_cast he
    simp only [Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [sum_inc p,congrArg (· * (p:ℚ)) he']
  rw [ht,sub_self,zero_mul,add_zero] at hs
  change 4*(p:ℚ)*f c ≤ _
  unfold segment
  linarith only [hs]
theorem diagonal_segment (g : Grid m) (hp : 0 < p) (hab : b ≤ a) {L : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ k → k ≤ p → ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*L (l+k)) :
    4*segment (fun i => m i (L i)) l p ≤
      ((p:ℚ)-2)*m l a + (p+2)*m (l+p) b + p*(m l b+m (l+p) a) := by
  refine (segment_le (a:=m l a) (b:=m (l+p) b)
    (c:=m l b + m (l+p) a - m l a - m (l+p) b) hp ?_).trans_eq (by ring)
  intro k hk hk'
  exact g.diagonal hp hk' l hab (hj k hk hk')
theorem total_segments (f : ℕ → ℚ) (p n : ℕ) :
    ∑ j ∈ range n, segment f (p*j) p = series (p*n) f := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,series,series,sum_range_add]
    simp only [segment,Nat.add_assoc]
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisStop -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.stable (h : d.good q p n = true) : Stable d.roof (p*n) := by
  obtain ⟨_,_,_,he,_⟩ := of_decide_eq_true h
  refine ⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have h' := Nat.cast_le (α:=ℚ) |>.mpr he
  simp only [roof,Nat.cast_mul,Nat.cast_add] at h' ⊢
  linarith only [h']
theorem Pitch.stop_anti (d : Pitch) : Antitone d.stop := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left d.y h) _))
theorem Pitch.stop_cap (h : d.stop i ≠ 0) : d.y*i ≤ 28892 := by
  by_contra! hh
  exact h (by simp [stop,Nat.sub_eq_zero_of_le hh.le])
theorem Pitch.left_stop (hi : d.y*i ≤ 28892) :
    (d.t:ℚ)*d.stop i ≤ d.z*(28892-d.y*(i:ℚ)) := by
  have h : d.t*d.stop i ≤ d.z*(28892-d.y*i) := Nat.mul_div_le _ _
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh
theorem Pitch.stops (d : Pitch) (n : ℕ) : Stops d.roof d.stop n := by
  intro i _
  by_cases h : d.stop i = 0
  · exact .inl h
  exact .inr (left_stop (stop_cap h))
theorem Pitch.right_stop (ht : 0 < d.t) (hi : d.y*i ≤ 28892) :
    d.z*(28892-d.y*(i:ℚ)) ≤ (d.t:ℚ)*(d.stop i+1) := by
  have h : d.z*(28892-d.y*i) < (d.stop i+1)*d.t :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h.le
  rw [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
  exact hh
theorem Pitch.chord (ht : 0 < d.t) (l : ℕ) (hk : k ≤ p) :
    ((p:ℚ)-k)*((if d.stop (l+p) = 0 then 0 else d.stop l-1:ℕ):ℚ) +
    (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ) ≤ (p:ℚ)*d.stop (l+k) := by
  by_cases h : d.stop (l+p) = 0
  · simp [h];positivity
  have hp := stop_cap h
  have hl := (Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
  have hs := (Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
  have ha : 1 ≤ d.stop (l+p) := Nat.pos_of_ne_zero h
  have hb := ha.trans (d.stop_anti (Nat.le_add_right l p))
  rw [ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
  have he := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (left_stop hl) he
  have h₂ := mul_le_mul_of_nonneg_left (left_stop hp) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_left (right_stop ht hs) (Nat.cast_nonneg (α:=ℚ) p)
  apply le_of_mul_le_mul_left _ (show 0 < (d.t:ℚ) by exact_mod_cast ht)
  rw [Nat.cast_add l p] at h₂
  rw [Nat.cast_add l k] at h₃
  linarith only [h₁,h₂,h₃]
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisArea -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.placed (h : d.good q p n = true) (g : Grid (mass q)) :
    Placed (mass q) (p*n) := by
  obtain ⟨_,_,_,_,hz⟩ := of_decide_eq_true h
  refine ⟨g,?_,fun i j hj => grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
  intro i j hi
  have he : mass q (p*n) 0 = 0 := grid_zero_at _ (by simpa using hz)
  exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem Pitch.flat_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    d.roof.u*(4*segment (fun i => mass q i 0) l p) ≤
      d.roof.u * flatUnits q p l (decide (d.u ≤ denRoof)) := by
  obtain ⟨_,hp,hp',_,_⟩ := of_decide_eq_true h
  by_cases hd : d.u ≤ denRoof
  · have hs : 0 ≤ d.roof.u := sub_nonneg.mpr (by exact_mod_cast hd)
    apply mul_le_mul_of_nonneg_left _ hs
    have hh := Hill.flat_segment g (by omega : 0 < p) l
    simp only [flatUnits,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
      (show 1 ≤ p by omega),Nat.cast_one,Nat.cast_ofNat]
    exact hh
  have hs : d.roof.u ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
  apply mul_le_mul_of_nonpos_left _ hs
  have hh := low_segment (g.xconvex 0) hp' l
  simp only [flatUnits,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
  exact hh
theorem Pitch.flat_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    d.roof.u*(4*series (p*n) (fun i => mass q i 0)) ≤ d.roof.u*d.flat q p n := by
  have hh := sum_le_sum (s:=range n) fun i _ => flat_segment h g (p*i)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,total_segments] at hh
  rw [flat,sumN_eq,Nat.cast_sum]
  exact hh
theorem Pitch.diag_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    4*segment (fun i => mass q i (d.stop i)) l p ≤
      diagUnits q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1) := by
  obtain ⟨ht,hp,_,_,_⟩ := of_decide_eq_true h
  have hl : d.stop (l+p)-1 ≤ if d.stop (l+p)=0 then 0 else d.stop l-1 := by
    have he := d.stop_anti (Nat.le_add_right l p)
    split <;> omega
  have hh := diagonal_segment (L:=d.stop) (l:=l) g (by omega : 0 < p) hl
    (fun k _ hk => chord ht l hk)
  rw [diagUnits]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2 ≤ p by omega),Nat.cast_ofNat]
  exact hh
theorem Pitch.diag_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    4*series (p*n) (fun i => mass q i (d.stop i)) ≤ d.diag q p n := by
  rw [diag,sumN_eq,Nat.cast_sum,← total_segments,Finset.mul_sum]
  exact sum_le_sum fun i _ => diag_segment h g (p*i)
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisMean -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem nat_sub_up (a b : ℕ) : (a:ℚ)-b ≤ ((a-b:ℕ):ℚ) := by
  rcases le_total a b with h|h
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
  rw [Nat.cast_sub h]
theorem Pitch.mean_bound (h : d.good q p n = true) (g : Grid (mass q)) :
    4*mean (mass q) d.roof.value (p*n) ≤ d.units q p n := by
  have hm := (stable h).to_ledger (d.stops _) (placed h g)
  have hi := flat_sum h g
  have hj := mul_le_mul_of_nonneg_left (diag_sum h g)
    (show (0:ℚ) ≤ d.z*(d.y:ℚ) by positivity)
  unfold units
  apply le_trans _ (nat_sub_up _ _)
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 4)).trans ?_
  rw [ledger,first_mass,first_full,first_column]
  unfold wall
  simp only [roof,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
  linarith only [hi,hj]
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
def Cue.origin (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.horiz (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.bend (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem area_width {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) : y^2+x ≤ 2*x*y := by
  nlinarith only [Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line (u : Cue) (lo hi a b i j τ : ℕ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ =
      u.origin r lo hi + ((denRoof:ℚ)-u.horiz r lo hi)*i +
      ((denRoof:ℚ)-u.vert r lo hi)*j + 2*u.bend r lo hi*((τ:ℚ)-j) := by
  have h₀ := area_width hy hxy
  have h₁ : r.y^2 ≤ 2*r.x*r.y := by omega
  have h₂ : r.x ≤ 2*r.x*r.y-r.y^2 := by omega
  have h₃ : r.y ≤ 2*r.x := by omega
  have h₄ : 1 ≤ 2*r.y := by omega
  unfold origin horiz vert bend denRoof
  simp only [tangent,envelope,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
    Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
  have hs : (scale12:ℚ) ≠ 0 := by norm_num [scale12]
  field_simp
  ring
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisRise -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
/- A vertical polynomial of degree τ has root multiplicity j ≤ τ.
The two nonnegative lengths j and τ-j pay the two slopes separately. -/
theorem pitch_rise (a b c z y i j τ : ℕ) (hj : j ≤ τ) :
    let v := max (denRoof-c) (2*z)
    let d : Pitch := ⟨a,b,v,1,0,y⟩
    (a:ℚ)+((denRoof:ℚ)-b)*i+((denRoof:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
       ≤ d.roof.value i τ := by
  intro v d
  have ha : (denRoof:ℚ)-c ≤ v :=
    (nat_sub_up _ _).trans (by exact_mod_cast (le_max_left (denRoof-c) (2*z)))
  have hb : 2*(z:ℚ) ≤ v := by exact_mod_cast (le_max_right (denRoof-c) (2*z))
  have hc : (j:ℚ) ≤ τ := by exact_mod_cast hj
  have htail : 0 ≤ d.roof.tail i τ := le_max_left ..
  have hv : ((denRoof:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j) ≤ v*(τ:ℚ) := by
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
  change _ ≤ (a:ℚ)+((denRoof:ℚ)-b)*i+(v:ℚ)*τ+d.roof.tail i τ
  linarith only [hv,htail]
theorem Cue.rise (u : Cue) (lo hi a b i j τ : ℕ) (hj : j ≤ τ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
      (u.pitch r lo hi).roof.value i τ := by
  rw [u.line lo hi a b i j τ hy hxy]
  exact pitch_rise (u.origin r lo hi) (u.horiz r lo hi) (u.vert r lo hi)
    (u.bend r lo hi) r.y i j τ hj
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisDensity -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
def density (h a b : ℕ) : ℚ :=
  57711357/100000000 - 151784763/(1000000*h) -
    (13067700/100000000)*(88021/a+88021/b)
theorem density_compare {A B c w : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hc : costCheck lo A B c w = true) :
    3*(c:ℚ) < 4*denRoof*88021*(w:ℚ)*density lo A B := by
  have hx := Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
  push_cast at hx
  unfold density
  have hl' : 0 < (lo:ℚ) := by exact_mod_cast hl
  have ha' : 0 < (A:ℚ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℚ) := by exact_mod_cast hb
  field_simp
  linarith only [hx]
theorem density_mono {A B : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hh : lo ≤ h) (ha' : A ≤ a) (hb' : B ≤ b) : density lo A B ≤ density h a b := by
  refine sub_le_sub (sub_le_sub le_rfl ?_) (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) (by norm_num))
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha')
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hb')
theorem denRoof_pos : 0 < (denRoof:ℚ) := by norm_num [denRoof,scale12]
theorem Pitch.deficit {a b : ℕ}
    (he : d.good q p n = true) (hg : Grid (mass q))
    (hl : 0 < lo) (ha : 0 < a) (hb : 0 < b)
    (hc : costCheck lo a b (d.units q p n) (wall q) = true)
    (htt : lo ≤ h) (ha' : a ≤ q.a*q.A) (hb' : b ≤ q.b*q.B) :
    mean (mass q) (fun i j => (3*h:ℚ)/denRoof*d.roof.value i j) (p*n) <
      density h (q.a*q.A) (q.b*q.B)*h*88021*wall q := by
  have hh := density_compare hl ha hb hc
  have hm := d.mean_bound he hg
  have ht := density_mono hl ha hb htt ha' hb'
  have hw := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall q by positivity)
  have hf : 3*mean (mass q) d.roof.value (p*n) <
      (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B) := by
    linarith only [hh,hm,hw]
  rw [mean_mul,div_mul_eq_mul_div]
  apply (div_lt_iff₀ denRoof_pos).mpr
  linarith only [mul_lt_mul_of_pos_left hf (show 0 < (h:ℚ) by exact_mod_cast hl.trans_le htt)]
end Iris71.Geo.Radial.Hill
end
end

/- IrisRadialFilter -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {m W : Form} {k : ℕ}
theorem Law.paid_step (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : Monotone (W i))
    (ho : ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
      paid (mass (tray F A B)) W n i * planeA F * planeB F := by
  obtain ⟨k,hk,hg'⟩ : ∃ k, (k = 14447 ∨ (n+1:ℚ) ≤ W i k) ∧
      ∀ Q ∈ successive U F i, ¬F ∣ Q → k ≤ (vertical F Q).natDegree := by
    by_cases hx : ∃ k, (n+1:ℚ) ≤ W i k
    · exact ⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn => Nat.find_min' hx (ho Q hQ hn)⟩
    exact ⟨14447,Or.inl rfl,fun Q hQ hn => (hx ⟨_,ho Q hQ hn⟩).elim⟩
  let q := tray F A B
  have hh : 6*((finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1))) ≤
      6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ) := by
    have h := Nat.cast_le (α:=ℚ) |>.mpr (p.success_rank l hu hg')
    rw [Nat.cast_add,Nat.cast_add] at h
    change _ ≤ 6*(finrank Ω (bin (tray F A B) i k):ℚ)-6*(finrank Ω (bin (tray F A B) (i+1) k):ℚ)
    linarith only [h]
  rw [mass_six,mass_six,← sub_mul,← sub_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (paid_le hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.paid_all (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : ∀ i < k, Monotone (W i))
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ i < k, ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*(finrank Ω U:ℚ) ≤ (∑ i ∈ range k, paid (mass (tray F A B)) W n i) * planeA F * planeB F := by
  have hr := sum_le_sum (s:=range k) (fun i hi => Law.paid_step p l hu hg
    (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
  have h₁ := mass_six (tray F A B) k 0
  rw [ht,zero_mul,zero_mul] at h₁
  have hn := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
  have hz : (finrank Ω (successive U F k):ℚ) = 0 :=
    le_antisymm (by linarith only [h₁,hn]) (Nat.cast_nonneg _)
  let f (j : ℕ) := (finrank Ω (successive U F j):ℚ)
  have hb := sum_backward f 0 k
  have hzx27 : f k = 0 := hz
  have hf : f 0 = (finrank Ω U : ℚ) := by unfold f; rw [success_zero]
  simp only [zero_add,hzx27,hf,sub_zero] at hb
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul] at hr
  rw [← hb]
  exact hr
theorem Law.integrate (p : Law F J N D G) (l : PlaneLaw P F d)
    (ha : 0 < planeA F) (hb : 0 < planeB F) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (hw : ∀ i < k, Monotone (W i)) (hw' : ∀ i < k, ∀ j, 0 ≤ W i j)
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ n, ∀ i < k, ∀ Q ∈ successive (V n) F i, ¬F ∣ Q →
      (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤ mean (mass (tray F A B)) W k * planeA F * planeB F := by
  have hg := mass_grid (A:=A) (B:=B) l ha hb
  rw [Finset.mul_sum]
  refine (sum_le_sum (s:=range t) (fun n _ => Law.paid_all p l (hu n) hg hw ht (ho n))).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (payments hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end Iris71.Geo.Radial.Hill
end
end

/- IrisAxisVolume -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem layer_bin (ha : 0 < q.a*q.A) (hb : 0 < q.b*q.B) (n : ℕ) :
    liftSpace g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  apply mem_bin.mpr
  intro e he
  have hb' := sections_le slots ![q.a*q.A-1,q.b*q.B-1] (marks5 g s t)
    (loadWeights (47313+h) (3*h)) (n+1) hQ
  rw [boxSpace,MvPolynomial.mem_restrictSupport_iff] at hb'
  obtain ⟨hx,hy,hs⟩ := hb' he
  have hs₀ : e 3 ≤ q.a*q.A-1 := hs 0
  have hs₁ : e 4 ≤ q.b*q.B-1 := hs 1
  simp only [allowed,Nat.mul_zero,Nat.add_zero]
  exact ⟨hx,hy,by omega,by omega⟩
def layerRank (g : Decoders) (s : K) (t : Finset K) (h : ℕ) (q : Tray) :=
  ∑ n ∈ range (horizon (h+19)), (finrank Ω (liftSpace g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem layer_lower (sp : SupplyPrice7101) (pk : Site g s t h) (hl : 961 ≤ h) (hh : h ≤ 5414)
    (ha : 0 < q.a*q.A) (ha' : q.a*q.A < p7000)
    (hb : 0 < q.b*q.B) (hb' : q.b*q.B < p7000) :
    density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b ≤ 6*layerRank g s t h q := by
  have he := sp pk hl hh ha ha' hb hb'
  change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
    ≤ layerRank g s t h q at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ) ≤ 6))
  unfold wall
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring
def load (d : Pitch) (h : ℕ) : Form := fun i j => (3*h:ℚ)/denRoof*d.roof.value i j
theorem Law.layer_upper (p : Law F J N D G) (l : PlaneLaw P F 1)
    (ha : 0 < planeA F) (hb : 0 < planeB F) (hA : 0 < A) (hB : 0 < B)
    (hd : d.good (tray F A B) u.step u.num = true)
    (hu : ∀ n i, ∀ Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i,
       ¬ F ∣ Q → (n+1:ℚ) ≤ load d h i ((vertical F Q).natDegree)) :
    6*layerRank g s t h (tray F A B) ≤
      mean (mass (tray F A B)) (load d h) (u.step*u.num) * planeA F * planeB F := by
  have he := Pitch.stable hd
  have hh := Pitch.placed hd (mass_grid l ha hb)
  have hn : (0:ℚ) ≤ (3*h:ℚ)/denRoof := div_nonneg (by positivity) denRoof_pos.le
  exact Law.integrate p l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
    (fun i _ j k hj => mul_le_mul_of_nonneg_left (he.mono i hj) hn)
    (fun i hi j => mul_nonneg hn (he.nonneg hi.le j))
    (hh.right _ 0 le_rfl) (fun n i _ => hu n i) (horizon (h+19))
end Iris71.Geo.Radial.Hill
end
end
end Twice
