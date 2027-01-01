import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.DiscUniform18
import ProximityPrize.SubmissionLower.SevenMean18
import ProximityPrize.SubmissionLower.Bay18
import ProximityPrize.SubmissionLower.DiscMark18
import ProximityPrize.SubmissionLower.MoveProof18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def bonusTable : ℕ → ℕ → ℕ → Tri → ℕ → ℤ
  | 6,0,4,(2,2,0),t => if t=0 then 36 else if t=1 then 16 else if t=2 then 4 else 0
  | 6,0,4,(3,0,1),t => if t=0 then 24 else if t=1 then 4 else if t=8 then 4 else 0
  | 6,0,4,(4,1,0),t => if t=0 then 24 else if t=1 then 4 else 0
  | 6,0,4,(6,0,0),t => if t=0 then 4 else 0
  | 6,0,5,(4,1,0),t => if t=0 then 24 else if t=1 then 4 else 0
  | 6,0,5,(6,0,0),t => if t=0 then 4 else 0
  | 6,0,6,(6,0,0),t => if t=0 then 4 else 0
  | 6,5,6,(6,0,0),_ => -4
  | _,_,_,_,_ => 0
def bonusRules (u k n loss : ℕ) : Bool :=
  tripleList.all fun v => if wt v = u ∧ n≤size v then
    tripleList.all fun x => if wt x≤u ∧ u≤wt x+k ∧ (wt x=u → n≤size x) then
      decide (moment x (restrict (u-loss) (bonusTable u k n v)) = (if x=v then 4 else 0))
      else true
    else true
theorem bon604 : bonusRules 6 0 4 4=true := by decide +kernel
theorem bon605 : bonusRules 6 0 5 5=true := by decide +kernel
theorem bon606 : bonusRules 6 0 6 6=true := by decide +kernel
theorem bon656 : bonusRules 6 5 6 1=true := by decide +kernel
theorem recover_bonus {u k n r : ℕ} (hu : u=6 ∨ u=7)
    {v : Tri} (hv : wt v=u) (hn : n≤size v) (hr : bonusRules u k n r=true) :
    ∃ f : Tri → ℤ, (∀ x,u-r<wt x → f x=0) ∧
      (∀ x, wt x≤u → u≤wt x+k → (wt x=u → n≤size x) →
        moment x f = if x=v then 4 else 0) := by
  refine ⟨restrict (u-r) (bonusTable u k n v),fun _ he => if_neg (not_le.mpr he),?_⟩
  intro x hx hk hm
  have h₀ := List.all_eq_true.mp hr v (in_list (by omega))
  simp only [if_pos (And.intro hv hn)] at h₀
  have h₁ := List.all_eq_true.mp h₀ x (in_list (by omega))
  simpa only [if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {u m t j i b : ℕ} {x y ν : Shape} {α β : k} {G H : Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable {n r : ℕ}
theorem bonus_bound18 [CharP k 2130706433] {h : Poly}
    (hu : u=6 ∨ u=7) (hν : ν 0=0) (hw : ord ν=u) (hH : Raw.index H=u)
    (he : ∀ r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
    (hm : Precision α β H m)
    (hj : (Polynomial.taylor (Polynomial.C β) h).coeff j ≠ 0)
    (hmin : ∀ x∈H.support,ord x=u → n≤size (pos x))
    (hr : bonusRules u (Polynomial.rootMultiplicity α
      ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true) (hr' : r≤u) :
    m+r≤ν.degree+Polynomial.rootMultiplicity α
      ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j := by
  let z := Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  have h₀ : wt (pos ν)=u := (pos_ord ν).trans hw
  obtain ⟨G,hg,hG⟩ := clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
  have hh : lineX α^(m+u) ∣ tube α β (dilation α 0 G) := by
    rw [hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
    exact mul_dvd_mul dvd_rfl hm.divides
  have he' (r : ℕ) : h.coeff r=G.coeff (ν+Finsupp.single 0 r) := by
    rw [cleared hg hG _ (by rw [head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
  have hne : h≠0 := fun ha => hj (by rw [ha,map_zero,Polynomial.coeff_zero])
  have hn : n≤size (pos ν) := by
    have hq := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [←Polynomial.coeff_natDegree,he] at hq
    have hw' : ord (ν+Finsupp.single 0 h.natDegree)=u := by
      rw [←pos_ord,head_pos,h₀]
    simpa only [head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
  obtain ⟨f,hf,hf'⟩ := recover_bonus hu h₀ hn hr
  have h₁ := probe_plus_diff hν h₀ he' hg hG hf' hmin β j
  have h₂ : m+u < (size (pos ν)+j)+(u-r)+(z+1) := by
    by_contra! hneg
    have hh' := probe_bound hf (scaled_dvd hh) hneg
    have hp := dvd_sub hh' h₁
    rw [sub_sub_cancel] at hp
    obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
    have hp' := dvd_mul_of_dvd_left hp x
    rw [mul_assoc,hx,mul_one] at hp'
    exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
  have h₃ := pos_degree ν
  change m+r≤ν.degree+z+j
  omega
theorem six_edge [CharP k 2130706433] {h : Poly}
    (hν : ν 0=0) (hw : ord ν=6) (hH : Raw.index H=6)
    (he : ∀ r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
    (hm : Precision α β H m)
    (hj : (Polynomial.taylor (Polynomial.C β) h).coeff j ≠ 0)
    (hmin : ∀ x∈H.support,ord x=6 → n≤size (pos x))
    (hn : 3≤n) (hn' : n≤6) :
    let z := Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
    m+min n 5≤ν.degree+3*z+j ∧
    3*m+n≤3*(ν.degree+j)+4*z ∧ m+n≤ν.degree+4*z+j := by
  let z := Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  have hh (k r t : ℕ) (ht : t≤n) (hx : bonusRules 6 k t r=true)
      (hr : r≤6) (he' : z=k) : m+r≤ν.degree+z+j :=
    bonus_bound18 (Or.inl rfl) hν hw hH he hm hj
      (fun x h h' => ht.trans (hmin x h h')) (by rw [←he'] at hx;exact hx) hr
  have hs := na2t (Or.inl rfl) hν hw hH he hm hj (n:=min n 5)
    (by omega) (by omega) (fun x h h' => (min_le_left ..).trans (hmin x h h'))
  change m+min n 5≤ν.degree+3*z+j ∧
    3*m+n≤3*(ν.degree+j)+4*z ∧ m+n≤ν.degree+4*z+j
  by_cases hz : z=0
  · have h₄ := hh 0 4 4
    have h₅ := hh 0 5 5
    have h₆ := hh 0 6 6
    by_cases hn₆ : 6≤n
    · have := h₆ hn₆ bon606 (by decide) hz
      omega
    by_cases hn₅ : 5≤n
    · have := h₅ hn₅ bon605 (by decide) hz
      omega
    by_cases hn₄ : 4≤n
    · have := h₄ hn₄ bon604 (by decide) hz
      omega
    omega
  by_cases hz' : z=1 ∧ 5≤n
  · have := nnb1 (Or.inl rfl) hν hw hH he hm hj
      (fun x h h' => hz'.2.trans (hmin x h h')) (six_rules hz'.1.le) (by omega)
    omega
  by_cases h : z=5 ∧ 6≤n
  · have := hh 5 1 6 h.2 bon656 (by decide) h.1
    omega
  omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSix18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
  {ρ : K →+* k} {fam : Family} {H : Form k} {ν : Shape} {μ : I → ℕ}
  {b j q n d a r p w c : ℕ}
def minOrder (H : Form k) (n : ℕ) :=
  ∀ x∈H.support,ord x=6 → n≤Harvest.size (Harvest.pos x)
theorem exists_minimal (hH : H≠0) (hu : Raw.index H=6) :
    ∃ ν : Shape, ν 0=0 ∧ ord ν=6 ∧ fiber H ν≠0 ∧
      2≤ν.degree ∧ ν.degree≤6 ∧ minOrder H ν.degree := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
  have hw : ord x=6 := he.symm.trans hu
  let T := H.support.filter (fun y => ord y=6)
  obtain ⟨y,hy,hmin⟩ := exists_min_image T (fun y => Harvest.size (Harvest.pos y))
    ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
  obtain ⟨hy,hv⟩ := mem_filter.mp hy
  have ht : (y.erase 0).degree=Harvest.size (Harvest.pos y) := by
    simp [deg_eq,Harvest.size,Harvest.pos]
  refine ⟨y.erase 0,Finsupp.erase_same ..,by simpa [ord_eq] using hv,erase_ne hy,?_⟩
  rw [ht]
  have hr : minOrder H (Harvest.size (Harvest.pos y)) :=
    fun z hz ht => hmin z (mem_filter.mpr ⟨hz,ht⟩)
  rw [ord_eq] at hv
  refine ⟨?_,?_,hr⟩ <;> simp only [Harvest.size,Harvest.pos] <;> omega
def order2 (n : ℕ) := if n≤4 then 7 else 10
def order3 (n : ℕ) := min n 5
theorem combined (hν : ν 0=0) (hw : ord ν=6) (hf : fiber H ν≠0)
    (hu : Raw.index H=6) (hn : 3≤ν.degree)
    (hmin : minOrder H ν.degree)
    (hm : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    LocalLaw (grid ρ) (word ρ fam) μ H ν (order2 ν.degree) ∧
    ∀ i, 2*μ i+order3 ν.degree≤2*ν.degree+Triad18.mid (grid ρ i) (word ρ fam i) (fiber H ν) := by
  have hv := Triad18.local_mid (Or.inl rfl) hν hw hu hf hm (t:=min ν.degree 5)
    (by omega) (by omega) (fun y hy hz => (min_le_left ..).trans (hmin y hy hz))
  refine ⟨?_,hv⟩
  unfold order2
  split
  · exact fun i => Harvest.nbn3 (Or.inl rfl) hν hw hu (fiber_coeff H ν) hf (hm i)
      (fun y hy h => hn.trans (hmin y hy h))
  · exact Disc18.four_local hν hw hu hf hm (fun y hy h => (by omega : 5≤ν.degree).trans (hmin y hy h))
open Scalar7109.Discs
def order4 (n : ℕ) := min n 5
theorem extra_law (hν : ν 0=0) (hw : ord ν=6) (hf : fiber H ν≠0)
    (hu : Raw.index H=6) (hn : 3≤ν.degree) (hn' : ν.degree≤6)
    (hmin : minOrder H ν.degree)
    (hm : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    (∀ i, μ i+order4 ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 3 (fiber H ν)) ∧
    (∀ i, 3*μ i+ν.degree≤3*ν.degree+Hexa18.narrow (grid ρ i) (word ρ fam i) (fiber H ν)) ∧
    (∀ i, μ i+ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 4 (fiber H ν)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨j,hj,he⟩ := attained hf (grid ρ i) (word ρ fam i) 3
    have h := (Harvest.six_edge hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').1
    unfold order4
    rw [he]
    omega
  · intro i
    obtain ⟨j,hj,he⟩ := Hexa18.narrow_attain hf (grid ρ i) (word ρ fam i)
    have h := (Harvest.six_edge hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.1
    rw [he]
    omega
  intro i
  obtain ⟨j,hj,he⟩ := attained hf (grid ρ i) (word ρ fam i) 4
  have h := (Harvest.six_edge hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.2
  rw [he]
  omega
def norm6 (a r p o f g : ℕ) := a+r+2*p+o+3*f+g
def sixBar (b n a r p o f g w c : ℕ) : AffineBar :=
  ⟨norm6 a r p o f g, (r*((order2 n+2)/3)+p*order3 n+o*order4 n+f*n+g*n)*262144+w*(132145*b),
    w,norm6 a r p o f g*n*262144+c*(b-n)⟩
include E in
theorem sixPay {a r p o f g w c d : ℕ}
    (hν : ν 0=0) (hw : ord ν=6) (hf : fiber H ν≠0)
    (hu : Raw.index H=6) (hn : 3≤ν.degree) (hn' : ν.degree≤6)
    (hmin : minOrder H ν.degree)
    (hm : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (h : Hexa18.Net 132145 d a r p o f g w c) (hd : H.totalDegree≤d+ν.degree)
    (hl : Hexa18.Line (grid ρ) (word ρ fam) 132145 a r p o f g w c (fiber H ν))
    (hc : w*132145≤c) :
    (sixBar H.totalDegree ν.degree a r p o f g w c).Pays (altitude 132145 H) (∑ i,μ i) := by
  obtain ⟨h₁,h₂⟩ := combined hν hw hf hu hn hmin hm
  obtain ⟨h₃,h₄,h₅⟩ := extra_law hν hw hf hu hn hn' hmin hm
  have ht := Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc
    h₁ h₂ h₃ h₄ h₅
  simp only [sixBar,norm6,AffineBar.Pays,add_assoc]
  simpa only [add_assoc] using ht
end Aster71.Contact.FluxSix18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSix18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
  {ρ : K →+* k} {fam : Family} {H : Form k} {ν : Shape} {μ : I → ℕ}
  {b j q n Δ ζ h : ℕ}
open DiscMark18 DiscDone18 MarkMove18
def Split (b j Δ ζ n : ℕ) : Prop :=
  ∃ a r p o f g w c d : ℕ, Hexa18.Net 132145 d a r p o f g w c ∧
    b≤d+n ∧ w*132145≤c ∧
    (∀ L S : ℕ,132145*b≤L → L≤j → (sixBar b n a r p o f g w c).Pays L S →
      178295*S ≤ 262144*(46150-Δ)+262144*L) ∧
    (∀ m U : ℕ,132145≤m → w*m+c<norm6 a r p o f g*U+w*132145 →
      262144*(m+ζ)≤178295*U)
def thin_rule (Δ : ℕ) : Rule :=
  ⟨178295,0,262144,262144*(46150-Δ),0,0⟩
def tag_rule (b ζ : ℕ) : Rule :=
  ⟨178295,0,0,178295*(b+6)*262144,262144*(132145+ζ),262144⟩
theorem shift_height (hh : h≤1074) (H : Form k) :
    altitude 132145 H+h*H.totalDegree ≤ altitude (131071+h) H+1074*H.totalDegree := by
  have hx : altitude 132145 H ≤ altitude (131071+h) H+(1074-h)*H.totalDegree := by
    apply altitude_iff.mpr
    intro i hi
    have hl : i.degree ≤ H.totalDegree := Finset.le_sup (f:=fun x => x.degree) hi
    rw [show 132145=131071+h+(1074-h) by omega,add_mul,←add_assoc]
    exact Nat.add_le_add (Raw.ceiling _ H i hi) (Nat.mul_le_mul_left _ hl)
  rw [Nat.sub_mul] at hx
  have := Nat.mul_le_mul_right H.totalDegree hh
  omega
include E in
theorem extract (hH : H≠0) (hu : Raw.index H=6)
    (ht : altitude 132145 H≤j)
    (hm : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hν : ν 0=0) (hw : ord ν=6) (hf : fiber H ν≠0)
    (hn : 3≤ν.degree) (hn' : ν.degree≤6) (hmin : minOrder H ν.degree)
    (h : ∀ n,3≤n → n≤6 → Split H.totalDegree j Δ ζ n) :
    178295*(∑ i,μ i) ≤ 262144*(46150-Δ)+262144*altitude 132145 H ∨
    ∃ P : Scalar7109.Discs.Biv k, Irreducible P ∧ P.natDegree=1 ∧
      262144*(height 132145 P+ζ)≤178295*(∑ i,agree (grid ρ) (word ρ fam) P i) := by
  obtain ⟨a,v,p,o,f,g,w,c,d,hp,hd,hc,h₁,h₂⟩ := h _ hn hn'
  by_cases hok : Hexa18.Line (grid ρ) (word ρ fam) 132145 a v p o f g w c (fiber H ν)
  · exact .inl (h₁ _ _ (altitude_degree 132145 hH) ht
      (sixPay (E:=E) hν hw hf hu hn hn' hmin hm hp hd hok hc))
  obtain ⟨Q,hQ,hq,hcost⟩ := marked_fail hok
  rw [zero_add] at hcost
  have hminQ := height_floor hQ.ne_zero 132145
  rw [hq,mul_one] at hminQ
  exact .inr ⟨Q,hQ,hq,h₂ _ _ hminQ hcost⟩
private theorem light_fit {b L L₀ s U : ℕ}
    (hx : L₀+h*b≤L+1074*b) (hs : 178295*s≤262144*(46150-Δ)+262144*L₀) :
    (thin_rule Δ).Holds b L h 0 s U := by
  simp only [Rule.Holds,thin_rule]
  constructor <;> omega
private theorem tag_fit {b L s U : ℕ}
    (hx : s≤262144*(b+6)) (hg : 262144*(n+ζ)≤178295*U) :
    (tag_rule b ζ).Holds b L h n s U := by
  simp only [Rule.Holds,tag_rule]
  constructor <;> omega
theorem settle_motion (hl : Reach18.High b 6 (unit18*q) j)
    (h₂ : Done b (unit18*q) (132024*b) j 2 6)
    (hb₁ : 8≤b) (hb₂ : b≤39)
    (h : ∀ n,3≤n → n≤6 → Split b j Δ ζ n)
    (h₀ : FullScope b 6 (unit18*q) 0 (132024*b) j 0 0 (thin_rule Δ))
    (h₁ : FullScope b 6 (unit18*q) 1 (132024*b) j 132145 (178295-ζ) (tag_rule b ζ)) :
    Bound18 b 6 q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
  subst b
  obtain ⟨_,_,_,_,_,c,hc₁,hc₂⟩ := pkt.chord
  obtain ⟨D,T,τ⟩ := nau9 ρ c hc₁ hc₂
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := field (E:=E) r.full.prime
  obtain ⟨δ₀,hd⟩ := Deck.has_shift hφ hf g.d
  have hj := hl.bound
  obtain ⟨s,hs⟩ := hl.high
  have hq := hl.tall
  rw [←hu] at hs hq
  have ht := Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
    (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
  have hfloor := τ.floor
  have htight := τ.tight
  have hlow := altitude_degree (131071+D.natDegree) r.prime.ne_zero
  have hle := (Nat.mul_le_mul_right H.totalDegree
    (show 132024≤131071+D.natDegree by omega)).trans hlow
  have hhi := (altitude_mono (show 131071+D.natDegree≤132145 by omega) H).trans ht
  choose μ hm using fun i => precision_exists r.toAtom (grid ρ i) (word ρ fam i)
  have hplans {m n : ℕ} {χ : I → ℕ} (hχ : ∀ i,χ i≤m) (hmark : Mark ρ fam χ n)
      (hp : Plans H.totalDegree 6 (unit18*q) (altitude (131071+D.natDegree) H)
        D.natDegree n (∑ i,μ i) (∑ i,χ i) m) : False := by
    rw [←hu] at hp
    exact plans_forbid τ r g hφ hf hd hb₁ hb₂ (by omega) (by omega) hm hχ hmark hp hj hhi
  obtain ⟨ν,hν,hw,hbase,hn,hn',hmin⟩ := exists_minimal r.prime.ne_zero hu
  by_cases h₂' : ν.degree=2
  · have hlocal := localLaw_of_precision (Or.inl rfl) hν hw hu hbase hm
    rw [←h₂'] at h₂
    obtain ⟨r₀,n₀,χ,hχ,hmark,hpaid⟩ := h₂ k ρ fam (fiber H ν) _ _ _ pkt.fits hfloor htight hle hhi hlow
      (fun _ hv hc => pressure (E:=E) (by decide) hbase htight hlocal hv hc)
    exact hplans hχ hmark hpaid
  rcases extract (E:=E) r.prime.ne_zero hu ht hm hν hw hbase (by omega) hn' hmin h with hcut|⟨P,hP,hdeg,hgain⟩
  · refine hplans (m:=0) (fun _ => le_rfl) (unmarked ρ fam)
      (h₀ _ _ _ _ _ hfloor htight hle hhi le_rfl le_rfl hlow ?_)
    exact light_fit (shift_height htight H) hcut
  have hmin := height_floor hP.ne_zero 132145
  rw [hdeg,mul_one] at hmin
  have hmax := agree_total_le IRSProfile.card_index hP hdeg (grid ρ) (word ρ fam)
  have hsum : ∑ i, μ i ≤ 262144*(H.totalDegree+6) := by
    refine (sum_le_sum (s:=univ) (fun i _ => contact_bound r.toAtom (hm i).divides)).trans ?_
    rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,hu]
  refine hplans (agree_le hP hdeg _ _) (linear_mark hP hdeg pkt.fits ρ)
    (h₁ _ _ _ _ _ hfloor htight hle hhi hmin (by omega) hlow ?_)
  exact tag_fit hsum hgain
end Aster71.Contact.FluxSix18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
namespace Aster71.Swell.MarkMove18
private theorem high13_6 : Reach18.High 13 6 54600000000000000 2536022 := by
  refine ⟨by decide,by decide +kernel,[⟨5773,3457,5815,106,2540517,66928267219388⟩,⟨3876,2320,3905,71,2548069,13601888185277⟩,⟨4077,2454,4119,75,2574196,16918356203217⟩,⟨5455,3371,5560,102,2626662,57965747539738⟩,⟨3573,2224,3630,64,2684257,11042776911070⟩,⟨2676,1730,2763,49,2850556,3852224524249⟩,⟨3687,2504,3835,64,3016392,16290067321226⟩,⟨5303,3645,5716,95,3387605,76288744177755⟩],?_⟩
  decide +kernel
private def rb13r0 : MarkRate := ⟨7180,2820,14704,1994545681⟩
private theorem goodb13r0 : (rb13r0).Valid 13 2 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro d hd hn
  change d≤11 at hn
  interval_cases d
  · exact ⟨5000,0,10000,1,by decide +kernel⟩
  · exact ⟨2308,256,15384,1,by decide +kernel⟩
  · exact ⟨16416,1108,111504,7,by decide +kernel⟩
  · exact ⟨5000,0,63460,3,by decide +kernel⟩
  · exact ⟨1250,0,26570,1,by decide +kernel⟩
  · exact ⟨1000,0,31820,1,by decide +kernel⟩
  · exact ⟨1000,0,31820,1,by decide +kernel⟩
  · exact ⟨2500,0,111920,3,by decide +kernel⟩
  · exact ⟨7352,0,342568,9,by decide +kernel⟩
  · exact ⟨5000,0,299480,7,by decide +kernel⟩
private theorem grantb13r0d0 : Info 0 13 6 54600000000000000 54600000000000000 54561773588 ⟨6,12,4,1,1,88139⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,195,3297389,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r0d0_1 : Scope 0 13 6 54600000000000000 0 1716312 2536022 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  grantb13r0d0.paid ⟨⟨720000,296460,3693090,546299,1169,0,⟨3500198969304691912728,260479678629906241452,0⟩⟩,⟨5355343766843217752832550,339156205,(Aster71.Swell.mesh18 74115 2 1 65345074 37110968 [1753388,470514,188381,96060,53455])⟩⟩ (by decide +kernel)
theorem scopeb13r0d0 : Scope 0 13 6 54600000000000000 0 1716312 2536022 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  entryb13r0d0_1
private theorem grantb13r0d2 : Info 2 13 6 54600000000000000 54600000000000000 54561773588 ⟨6,24,7,2,2,88158⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,223,3768445,114800,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r0d2_1 : Scope 2 13 6 54600000000000000 0 1716312 2126953 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  grantb13r0d2.paid ⟨⟨597870,248015,1884759,469137,2430,0,⟨1889076734163433559610,106918649188679037600,0⟩⟩,⟨1914110770788530306033872,164018330,(Aster71.Swell.mesh18 49603 2 2 67850020 20791208 [3394246,1161284])⟩⟩ (by decide +kernel)
private theorem entryb13r0d2_2 : Scope 2 13 6 54600000000000000 0 2126954 2536022 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  grantb13r0d2.paid ⟨⟨597870,278632,1884759,464359,1715,0,⟨2206473515573558192623,157517618089290579441,0⟩⟩,⟨3399981859213393966668099,198972834,[(92877,110164465),(185755,152186263)]⟩⟩ (by decide +kernel)
theorem scopeb13r0d2 : Scope 2 13 6 54600000000000000 0 1716312 2536022 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  (Scope.joinL entryb13r0d2_1 entryb13r0d2_2)
private theorem grantb13r0d3 : Info 3 13 6 54600000000000000 54592510347792501 54554283936 ⟨6,22,4,1,2,88247⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,357,6045213,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r0d3_1 : Scope 3 13 6 54600000000000000 0 1716312 2536022 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  grantb13r0d3.paid ⟨⟨781200,324000,2262585,598803,1691,0,⟨5069882097168864354690,356882947941782121142,0⟩⟩,⟨6809221243357717774965603,378506329,(Aster71.Swell.mesh18 27000 1 1 71717280 23124702 [3447139,1151261,498988,257550,149561,94453,63509,44837,32914])⟩⟩ (by decide +kernel)
theorem scopeb13r0d3 : Scope 3 13 6 54600000000000000 0 1716312 2536022 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  entryb13r0d3_1
private theorem runb13r0 : FullScope 13 6 54600000000000000 0 1716312 2536022 0 0 ⟨10000,26738273200,14704,27182882491,0,0⟩ :=
  full_scope scopeb13r0d0 (by omega) scopeb13r0d2 scopeb13r0d3
private theorem doneb13r0 : Start 13 54600000000000000 1716312 2536022 2 6 (rb13r0) :=
  start goodb13r0 runb13r0
private def rb13r1 : MarkRate := ⟨6508,3492,14704,2031985393⟩
private theorem goodb13r1 : (rb13r1).Valid 13 2 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro d hd hn
  change d≤11 at hn
  interval_cases d
  · exact ⟨5000,0,10000,1,by decide +kernel⟩
  · exact ⟨9524,3968,80952,5,by decide +kernel⟩
  · exact ⟨15072,3124,119568,7,by decide +kernel⟩
  · exact ⟨5000,0,65476,3,by decide +kernel⟩
  · exact ⟨1250,0,27242,1,by decide +kernel⟩
  · exact ⟨1164,0,29048,1,by decide +kernel⟩
  · exact ⟨1000,0,32984,1,by decide +kernel⟩
  · exact ⟨2500,0,115952,3,by decide +kernel⟩
  · exact ⟨7352,0,354664,9,by decide +kernel⟩
  · exact ⟨5000,0,308888,7,by decide +kernel⟩
private theorem grantb13r1d0 : Info 0 13 6 54600000000000000 54600000000000000 54561773588 ⟨6,12,4,1,1,88139⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,195,3297389,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r1d0_1 : Scope 0 13 6 54600000000000000 1 1716312 2126953 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d0.paid ⟨⟨781200,330446,3960250,615926,2303,6,⟨5746898997657566806385,359048337941275712726,436799686496149196770⟩⟩,⟨6789223995023068675124288,367220112,(Aster71.Swell.pairs18 126 2581 52712612 152757 2581 1042 2 340586 0x26b9cb0716c8907005f82d5222feaa2a397a935b04504948cac534177126fbe01bc9446878d66c2282a2d2833abf3a4127500f31e4c267b3405d8459c6d72a440762442da086a73cc66e06ab43d5820b7c95027b9a6789d8f57bf1b66470421731a4b31cae7338b806fd419f8fe7a8fa03e9638fbee48a410f2214a9b67a970cf1fe3fa074320362dd8e09634794e1e5593081c089122018bc33a1c4ab8932dd22fbb592d814d16643f5fd9aa3b13aad99f85ebafe8f1f2d7124a79b58568735034685608e7f8f81cceef4ceda9eed0c0ab1541596fc7169e680f5ff122d3cd9b9a48b53e3369d30c3eb132dcbd503de1f1d29cc2b07f61b26c4d213cbbfe279c4033518d689708675b6796aa37c09049bbd2a3c933d7ebfd60c09ac8b81b202fd)⟩⟩ (by decide +kernel)
private theorem entryb13r1d0_2 : Scope 0 13 6 54600000000000000 1 2126954 2536022 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d0.paid ⟨⟨781200,358534,3176137,589621,931,2,⟨5629805600923513445659,490547118829763459986,70778843373583612021⟩⟩,⟨11283627545956328442610725,411431461,(Aster71.Swell.mesh18 286827 4 1 106973159 74774930 [1484483,379611])⟩⟩ (by decide +kernel)
theorem scopeb13r1d0 : Scope 0 13 6 54600000000000000 1 1716312 2536022 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  (Scope.joinL entryb13r1d0_1 entryb13r1d0_2)
private theorem grantb13r1d2 : Info 2 13 6 54600000000000000 54600000000000000 54561773588 ⟨6,24,7,2,2,88158⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,223,3768445,114800,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r1d2_1 : Scope 2 13 6 54600000000000000 1 1716312 1922419 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d2.paid ⟨⟨517840,219506,1734087,422455,2620,5,⟨1239072810476522092377,60077457660106547327,120348322997536423586⟩⟩,⟨1093137273373883002746354,140717131,(Aster71.Swell.mesh18 43901 2 2 56835423 16207735 [5697743,810587])⟩⟩ (by decide +kernel)
private theorem entryb13r1d2_2 : Scope 2 13 6 54600000000000000 1 1922420 2126953 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d2.paid ⟨⟨517840,227168,1439292,414339,2089,4,⟨1239176361806304833821,70518329012108218989,83826198762360560663⟩⟩,⟨1214330761187973791517378,146420299,(Aster71.Swell.mesh18 181735 4 1 56508751 19967934 [2658052,854081])⟩⟩ (by decide +kernel)
private theorem entryb13r1d2_3 : Scope 2 13 6 54600000000000000 1 2126954 2536022 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d2.paid ⟨⟨511000,238163,1884759,402775,1649,2,⟨1229580422315834122696,83140166644192628732,36466481944215703831⟩⟩,⟨1679270636316410453581668,172013220,(Aster71.Swell.mesh18 89311 6 2 82004059 7693113 [3316177,1847257,1040029,618267,387246])⟩⟩ (by decide +kernel)
theorem scopeb13r1d2 : Scope 2 13 6 54600000000000000 1 1716312 2536022 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  (Scope.joinL entryb13r1d2_1 (Scope.joinL entryb13r1d2_2 entryb13r1d2_3))
private theorem grantb13r1d3 : Info 3 13 6 54600000000000000 54592510347792501 54554283936 ⟨6,22,4,1,2,88247⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,357,6045213,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r1d3_1 : Scope 3 13 6 54600000000000000 1 1716312 1922419 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d3.paid ⟨⟨465000,194242,2131022,374858,2071,5,⟨759594560398879769372,39118767207968833436,66825058609998374110⟩⟩,⟨812196855573699430287529,222550090,(Aster71.Swell.mesh18 97121 10 1 38514175 3859534 [2023477,3492177,565975,162897,95444,60531,40810,29945,20205,16185,12670,10161,8326,6952,5904,5090,4448])⟩⟩ (by decide +kernel)
private theorem entryb13r1d3_2 : Scope 3 13 6 54600000000000000 1 1922420 2126953 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d3.paid ⟨⟨465000,200794,1666568,365200,1450,4,⟨740251357378399135634,46641892431293677763,40729687951946788624⟩⟩,⟨901650028539884304718208,231699079,(Aster71.Swell.mesh18 100397 10 1 35444922 7219733 [1857739,759461,358767,191656,112372,73448,49022,34781,24573,20573,15256,11145,11045,8303,5952,7095,5239])⟩⟩ (by decide +kernel)
private theorem entryb13r1d3_3 : Scope 3 13 6 54600000000000000 1 2126954 2536022 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  grantb13r1d3.paid ⟨⟨465000,214946,1715095,358007,983,2,⟨767539840157644820229,59592858340219542490,16044657070948025645⟩⟩,⟨1326741121756807233519491,257090733,(Aster71.Swell.mesh18 107473 4 1 63732827 24328481 [2749065,858405,362692,186296,107913])⟩⟩ (by decide +kernel)
theorem scopeb13r1d3 : Scope 3 13 6 54600000000000000 1 1716312 2536022 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  (Scope.joinL entryb13r1d3_1 (Scope.joinL entryb13r1d3_2 entryb13r1d3_3))
private theorem runb13r1 : FullScope 13 6 54600000000000000 1 1716312 2536022 132145 174779 ⟨10000,27090594736,14704,27594719323,1994545681,14704⟩ :=
  full_scope scopeb13r1d0 (by omega) scopeb13r1d2 scopeb13r1d3
private theorem doneb13r1 : Start 13 54600000000000000 1716312 2536022 2 6 (rb13r1) :=
  doneb13r0.step (by decide) (n:=174779) (by decide) goodb13r1 runb13r1
private def rb13r2 : MarkRate := ⟨4517,5483,15483,2159940000⟩
private theorem goodb13r2 : (rb13r2).Valid 13 2 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro d hd hn
  change d≤11 at hn
  interval_cases d
  · exact ⟨4517,0,10966,1,by decide +kernel⟩
  · exact ⟨3551,11932,92898,5,by decide +kernel⟩
  · exact ⟨13551,11932,188694,9,by decide +kernel⟩
  · exact ⟨4034,1449,78211,3,by decide +kernel⟩
  · exact ⟨29034,8381,623184,22,by decide +kernel⟩
  · exact ⟨1250,0,30966,1,by decide +kernel⟩
  · exact ⟨8551,2415,404436,10,by decide +kernel⟩
  · exact ⟨15483,0,619347,16,by decide +kernel⟩
  · exact ⟨2500,0,131847,3,by decide +kernel⟩
  · exact ⟨48068,1279,2994819,63,by decide +kernel⟩
private theorem grantb13r2d0 : Info 0 13 6 54600000000000000 54600000000000000 54561773588 ⟨6,12,4,1,1,88139⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,195,3297389,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r2d0_1 : Scope 0 13 6 54600000000000000 1 1716312 1922419 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨456480,190633,3590139,473309,8180,6,⟨1350883813671381471353,0,315332251976606381344⟩⟩,⟨925864147026143682867906,208091818,(Aster71.Swell.mesh18 76253 2 1 55543086 34453473 [3916575,1232811])⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_2 : Scope 0 13 6 54600000000000000 1 1922420 2024686 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨435674,197252,3496537,453012,8071,5,⟨1307240198575677862103,87665919643101013,266224839543391641001⟩⟩,⟨882253748493426468241122,215045237,(Aster71.Swell.mesh18 49313 3 1 41514971 9861476 [3469616,1728507,906457,515055,314984,207368,141687,100287,76006])⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_3 : Scope 0 13 6 54600000000000000 1 2024687 2126953 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨400287,181606,3180293,423414,7110,7,⟨996989370693436271931,7547346179728288,261792022070934273613⟩⟩,⟨795852526390697939456130,197950954,[(60535,73336256),(121070,134356330)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_4 : Scope 0 13 6 54600000000000000 1 2024687 2126953 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨402413,183092,3180293,460213,7205,11,⟨1225898388093728844290,27407101528867030,447416292942257589903⟩⟩,⟨819767401355405679589151,199544915,[(61030,73865399),(122061,135417948)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_5 : Scope 0 13 6 54600000000000000 1 2126954 2229221 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨392902,182571,3130149,422064,7110,7,⟨999006344191892434649,0,262578249515936434537⟩⟩,⟨794686217347430271404489,198924502,[(60857,73511694),(121714,134955205)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_6 : Scope 0 13 6 54600000000000000 1 2126954 2229221 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨381677,184070,3022171,446880,7110,11,⟨1158355449365229809125,0,427965885545197074120⟩⟩,⟨792472239572868126121695,200411670,[(61356,73712928),(122713,135846809)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_7 : Scope 0 13 6 54600000000000000 1 2229222 2331488 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨388840,190783,3062623,415334,7015,6,⟨1060632397284374909858,0,243271812183902580318⟩⟩,⟨899617745441037534612645,207646586,[(63594,76197287),(127188,140691177)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_8 : Scope 0 13 6 54600000000000000 1 2229222 2331488 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨408323,197043,3222300,469198,7350,10,⟨1482334236011849382525,0,497952792725212464189⟩⟩,⟨1039855858582635110901933,214524436,[(65681,78875792),(131362,145403759)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_9 : Scope 0 13 6 54600000000000000 1 2331489 2433755 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨397027,205098,3096282,431486,7336,6,⟨1319560334063942958905,0,303869669796840705371⟩⟩,⟨1144562066899793144590078,223018067,[(68366,81336728),(136732,150939121)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_10 : Scope 0 13 6 54600000000000000 1 2331489 2433755 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨395000,206452,3105300,465600,7434,10,⟨1587408110135469373768,0,541381302939020420109⟩⟩,⟨1162779671529151717398294,224472845,[(68817,81824729),(137634,151908921)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d0_11 : Scope 0 13 6 54600000000000000 1 2433756 2536022 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d0.paid ⟨⟨371528,209216,3022171,387461,6965,2,⟨1087216078186896890686,0,93338791636502326475⟩⟩,⟨878878897784607033992395,227324097,(Aster71.Swell.mesh18 52304 5 1 36893594 4651414 [2251364,1431527,884643,556765,365864,248436,175411,127906,94875,74708,57808,46197,37524,29867,26864,21797,18603])⟩⟩ (by decide +kernel)
theorem scopeb13r2d0 : Scope 0 13 6 54600000000000000 1 1716312 2536022 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  (Scope.joinL entryb13r2d0_1 (Scope.joinL entryb13r2d0_2 (Scope.joinL (Scope.joinN entryb13r2d0_3 entryb13r2d0_4) (Scope.joinL (Scope.joinN entryb13r2d0_5 entryb13r2d0_6) (Scope.joinL (Scope.joinN entryb13r2d0_7 entryb13r2d0_8) (Scope.joinL (Scope.joinN entryb13r2d0_9 entryb13r2d0_10) entryb13r2d0_11))))))
private theorem grantb13r2d2 : Info 2 13 6 54600000000000000 54600000000000000 54561773588 ⟨6,24,7,2,2,88158⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,223,3768445,114800,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r2d2_1 : Scope 2 13 6 54600000000000000 1 1716312 1922419 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨381608,168424,1496983,400100,7101,6,⟨744423495529832393338,0,178516482212822182228⟩⟩,⟨378573226203059969977892,99421080,[(56141,51467437),(112283,73148680)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_2 : Scope 2 13 6 54600000000000000 1 1922420 2024686 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨368736,168424,1456909,384036,6869,5,⟨683680019589693497928,47246661245050163,139794837301008235756⟩⟩,⟨364231436179836316427688,99121562,[(56141,50871048),(112283,72737168)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_3 : Scope 2 13 6 54600000000000000 1 2024687 2126953 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨400287,183860,1934066,416889,7205,5,⟨976992638969963126638,119118125020085224,193437417160102605598⟩⟩,⟨502599358057172083057880,110150838,(Aster71.Swell.mesh18 18386 1 2 53385323 9761261 [4008218,2227424])⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_4 : Scope 2 13 6 54600000000000000 1 2126954 2229221 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨392902,183541,1913520,422064,7110,7,⟨1009984638778972178374,0,265459105622345161309⟩⟩,⟨523239964088991464705100,109820146,[(61181,58964285),(122361,81729543)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_5 : Scope 2 13 6 54600000000000000 1 2126954 2229221 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨381677,184070,1913520,446880,7110,11,⟨1158355449365229809125,0,427965885545197074120⟩⟩,⟨512985795009082759876771,110028836,[(61357,58927235),(122713,81817871)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_6 : Scope 2 13 6 54600000000000000 1 2229222 2331488 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨399831,191466,1566483,425149,7109,6,⟨1123860038650731788985,24041035994291381,255296433480717923144⟩⟩,⟨575017786919042614007273,112068979,[(63823,56594424),(127645,81842866)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_7 : Scope 2 13 6 54600000000000000 1 2229222 2331488 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨406154,198090,1913520,467604,7350,10,⟨1486023118378845884087,0,500830704319264366477⟩⟩,⟨669841131402277277212080,117563892,[(66031,61778264),(132061,86898082)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_8 : Scope 2 13 6 54600000000000000 1 2331489 2433755 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨395000,207843,1530367,410608,7153,3,⟨1221150372950120666887,33425759963039092,150486086941070551498⟩⟩,⟨635928768521798516376485,120502810,(Aster71.Swell.mesh18 77941 6 2 48318237 5486955 [2760723,1816200,1153088,741561,489704])⟩⟩ (by decide +kernel)
private theorem entryb13r2d2_9 : Scope 2 13 6 54600000000000000 1 2433756 2536022 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d2.paid ⟨⟨395000,225510,1496983,411758,7394,2,⟨1429165198483081033245,0,122374484803870652960⟩⟩,⟨903995402312879948746149,129683638,[(75171,61825020),(150341,93175273)]⟩⟩ (by decide +kernel)
theorem scopeb13r2d2 : Scope 2 13 6 54600000000000000 1 1716312 2536022 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  (Scope.joinL entryb13r2d2_1 (Scope.joinL entryb13r2d2_2 (Scope.joinL entryb13r2d2_3 (Scope.joinL (Scope.joinN entryb13r2d2_4 entryb13r2d2_5) (Scope.joinL (Scope.joinN entryb13r2d2_6 entryb13r2d2_7) (Scope.joinL entryb13r2d2_8 entryb13r2d2_9))))))
private theorem grantb13r2d3 : Info 3 13 6 54600000000000000 54592510347792501 54554283936 ⟨6,22,4,1,2,88247⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,357,6045213,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb13r2d3_1 : Scope 3 13 6 54600000000000000 1 1716312 1922419 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨453486,198555,2609839,474846,8402,6,⟨1459297662070321807020,0,348859262078566862661⟩⟩,⟨1088574385196952151936023,217419620,[(66185,81897086),(132370,147829351)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_2 : Scope 3 13 6 54600000000000000 1 1922420 2024686 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨438190,198555,2539974,455783,8127,5,⟨1340645139300848263332,57844664040323646,273199278491199387478⟩⟩,⟨850012156367894133578677,217421302,(Aster71.Swell.mesh18 74458 3 1 48389304 18321307 [4371444,1755189,823320,443128,261547])⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_3 : Scope 3 13 6 54600000000000000 1 2024687 2126953 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨400287,181606,2294135,423414,7110,7,⟨996989370693436271931,7547346179728288,261792022070934273613⟩⟩,⟨733701000748146007701935,198985856,[(60535,74489455),(121070,134982186)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_4 : Scope 3 13 6 54600000000000000 1 2024687 2126953 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨402413,183092,2294135,460213,7205,11,⟨1225898388093728844290,27407101528867030,447416292942257589903⟩⟩,⟨755411649665381747531802,200559243,[(61030,75021202),(122061,136044815)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_5 : Scope 3 13 6 54600000000000000 1 2126954 2229221 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨392902,183541,2270021,422064,7110,7,⟨1009984638778972178374,0,265459105622345161309⟩⟩,⟨742757389439937105669756,201044881,[(61180,75051879),(122360,136294419)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_6 : Scope 3 13 6 54600000000000000 1 2126954 2229221 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨381677,184070,2185784,446880,7110,11,⟨1158355449365229809125,0,427965885545197074120⟩⟩,⟨726149463718492157914954,201457571,[(61356,74871005),(122713,136471966)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_7 : Scope 3 13 6 54600000000000000 1 2229222 2331488 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨389713,190245,2193453,415810,7006,6,⟨1058273731919638933988,0,242177034826267984880⟩⟩,⟨817202944529325597434066,208280466,[(63415,77111306),(126830,140903174)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_8 : Scope 3 13 6 54600000000000000 1 2229222 2331488 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨406154,198090,2285905,467604,7350,10,⟨1486023118378845884087,0,500830704319264366477⟩⟩,⟨961456263034146769870251,216842201,[(66030,80300139),(132060,146718396)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_9 : Scope 3 13 6 54600000000000000 1 2331489 2433755 132145 152189 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨389713,206187,2128601,425367,7297,6,⟨1290771564138402559529,0,299781227191878448859⟩⟩,⟨1034732788850535969848275,225389732,[(68729,82499533),(137458,152131933)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_10 : Scope 3 13 6 54600000000000000 1 2331489 2433755 152190 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨397098,209215,2161456,468557,7494,10,⟨1650123085179123566216,0,563695616273015720936⟩⟩,⟨1101348609959856836935187,228656679,[(69738,83722033),(139476,154371447)]⟩⟩ (by decide +kernel)
private theorem entryb13r2d3_11 : Scope 3 13 6 54600000000000000 1 2433756 2536022 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  grantb13r2d3.paid ⟨⟨389713,219592,2081793,406279,7297,2,⟨1317743758567083427652,0,112997174377869555379⟩⟩,⟨991874058853935029739443,239913154,(Aster71.Swell.mesh18 27449 1 1 47898047 21977796 [4171200,1525238,687483,556127,559022])⟩⟩ (by decide +kernel)
theorem scopeb13r2d3 : Scope 3 13 6 54600000000000000 1 1716312 2536022 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  (Scope.joinL entryb13r2d3_1 (Scope.joinL entryb13r2d3_2 (Scope.joinL (Scope.joinN entryb13r2d3_3 entryb13r2d3_4) (Scope.joinL (Scope.joinN entryb13r2d3_5 entryb13r2d3_6) (Scope.joinL (Scope.joinN entryb13r2d3_7 entryb13r2d3_8) (Scope.joinL (Scope.joinN entryb13r2d3_9 entryb13r2d3_10) entryb13r2d3_11))))))
private theorem runb13r2 : FullScope 13 6 54600000000000000 1 1716312 2536022 132145 172233 ⟨10000,29472684559,15483,29002220000,2031985393,14704⟩ :=
  full_scope scopeb13r2d0 (by omega) scopeb13r2d2 scopeb13r2d3
private theorem doneb13r2 : Start 13 54600000000000000 1716312 2536022 2 6 (rb13r2) :=
  doneb13r1.step (by decide) (n:=172233) (by decide) goodb13r2 runb13r2
theorem moneyb13 : Done 13 54600000000000000 1716312 2536022 2 6 :=
  doneb13r2.done (by decide) (by decide)
end Aster71.Swell.MarkMove18
end
