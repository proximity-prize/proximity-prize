import ProximityPrize.SubmissionLower.HingeEdges
import ProximityPrize.SubmissionLower.Slateord9_5
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}

theorem reserve_total (d n : ℕ) :
    columns a w w d n ≤ (∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
      finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  exact ht

theorem hybrid_rank (hm : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    p*(∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
    q*(∑ i,shortCost A U (M-r*μ i)) ≤ 262144*δ := by
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := shortCost A U (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := hm.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      hm.degree hm.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := hm.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  exact hb

theorem hybrid_surplus (hh : Atom R H) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hb : H.totalDegree≤a) (hu : Raw.index H≤w)
    (hr : ∑ i,leftRank H a w (131071+D.natDegree) (n+D.natDegree*a) (m-e*μ i)
      (pin i) (msg i) ≤ 262144*δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := (reserve_total (H:=H) (131071+h) (n+h*a)).trans (Nat.add_le_add_right hr _)
  have h₆ := archive_rank (l:=l) hh hD hb hu S.stable pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

theorem unit_precision (α β : k) : Precision α β 1 0 := by
  constructor
  · rw [pow_zero]; exact one_dvd _
  rw [map_one,pow_one,lineX,C_dvd_iff_dvd_coeff]
  intro h
  have hh := h 0
  simp only [coeff_one,if_pos rfl] at hh
  have := Polynomial.natDegree_le_of_dvd hh (by simp)
  simp [localX] at this

theorem rise (hh : h≤1007) (H : Form k) :
    altitude 132078 H ≤ altitude (131071+h) H + 1007*H.totalDegree := by
  apply altitude_iff.mpr
  intro x hx
  have hb := Raw.ceiling (131071+h) H x hx
  have ht : x.sum (fun _ v => v) ≤ H.totalDegree := Finset.le_sup (f:=fun y : Shape => y.sum fun _ v => v) hx
  change Finsupp.degree x ≤ H.totalDegree at ht
  nlinarith only [hb,Nat.mul_le_mul_left 1007 ht,Nat.zero_le (h*Finsupp.degree x)]

variable {o : Tiers} {μ₀ : I → ℕ}
theorem hybrid_reject (τ : Swell.Trace ρ fam D S) (hh : Rich fam jets R H n)
    (g : Concrete k fam jets) (hdeg : H.totalDegree≤a)
    (hc : Allows H.totalDegree (Raw.index H) 0 0 n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ₀ i))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H) m e+D.natDegree*a) :
    finrank k (archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b) ≤
    (l+1)*o.cap + (l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (b-altitude (131071+D.natDegree) H) := by
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b
  have ht' := ht
  simp only [Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨_,_,_,_,hu,_,hw,_⟩,_⟩,_⟩ := ht'
  have hn : ¬ toE H ∣ toE (1 : Form k) := by
    rw [map_one]
    exact fun hd => hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
  have ho : Raw.index (1 : Form k)=0 := by simp [Raw.index,weightedTotalDegree]
  have hx : altitude (131071+D.natDegree) (1 : Form k)=0 := by simp [altitude,weightedTotalDegree]
  obtain ⟨U,hU,hi,hj⟩ := τ.step (V:=V) (b:=b) hh g hn
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w)
    (by rw [totalDegree_one,ho];exact hc) ht hμ
    (fun i => unit_precision _ _) (by rw [hx,add_zero];exact ha)
    (by rw [hx,add_zero];exact hb) (by simp only [add_zero]; exact le_rfl)
  have he := hU.trans (show V≤physically k l a w (131071+D.natDegree) b from archive_le)
  have hz := layer_stop (H:=H) (r:=0) he (fun P hP => hj P hP.1)
  rw [layer_start he] at hz
  exact hi.trans (Nat.add_le_add_left hz _)

structure Joined (b u n A U L h : ℕ) : Prop where
  witness : ∃ (a w l m e M r p q δ δ₀ x : ℕ) (o : Tiers),
    0<r ∧ M≤186 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    Allows b u 0 0 n x ∧ o.test b u a w l e x (w/3) (2*w/3)=true ∧
    Biv.allowed (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e ∧
    Good b u a w l m e δ₀ o.cap L h ∧
    0<p ∧ 262144*δ+q*(132078*degBox A U) ≤
          p*(262144*δ₀)+q*((M*178324-r*(L+1007*b))*sizeBox A U)

structure JointSeed (b u n A U : ℕ) : Prop where
  reduced : A+b≤251 ∧ U+u≤109
  tall : Below b u (251+b) (109+u) n
  care : ∀ L h, h≤1007 → (131071+h)*b≤L → L≤(b+u)*178324 → Joined b u n A U L h

theorem JointSeed.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132078) (τ : Swell.Trace ρ fam D S)
    (s : JointSeed H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178324 ≤ altitude 132078 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  let d := 131071+D.natDegree
  let L₀ := altitude d H
  have hd : d≤132078 := by have := τ.wide; unfold d; omega
  have hl := (altitude_mono hd H).trans (le_of_not_ge ht)
  obtain ⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hgood,hp,hsum⟩ :=
    (s.care L₀ _ τ.wide (altitude_degree _ h.prime.ne_zero) hl).witness
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  let cap := limitAt d L₀ m e+D.natDegree*a
  have hrank := hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
  let v := ∑ i,shortCost A U (M-r*μ i)
  have he : v < columns A U U 132078 (M*178324-r*altitude 132078 H) := by
    by_contra! hle
    have hcol := (linear_lower A U 132078 (M*178324-r*altitude 132078 H)).trans
      (Nat.add_le_add_right hle _)
    have hshift := Nat.sub_le_sub_left (Nat.mul_le_mul_left r (rise τ.wide H)) (M*178324)
    have hv := Nat.mul_le_mul_left q ((Nat.mul_le_mul_right (sizeBox A U) hshift).trans hcol)
    rw [mul_add q] at hv
    have hb : ∑ i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i) ≤
        262144*δ₀ := by
      apply Nat.le_of_mul_le_mul_left _ hp
      unfold v at hv
      change q*((M*178324-r*(L₀+1007*H.totalDegree))*sizeBox A U) ≤ q*(∑ i,shortCost A U (M-r*μ i))+q*(132078*degBox A U) at hv
      omega
    obtain ⟨g⟩ := src.table
    have hz := hybrid_reject (b:=cap) τ h g hm.degree hx htest hμ had rfl
    exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
      hb hbound hgood)
  obtain ⟨F,hF,h0,hg⟩ := split_right (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i => M-r*μ i) he
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude 132078 (H^j*F) = j*altitude 132078 H + altitude 132078 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132078 (H^r*F) < M*178324 := by
    rw [hx]
    omega
  have hk : altitude 132078 (H*F) < M*178324 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132078 H) (show 1≤r from hr)
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=46246) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

structure Bridge where
  top : ℕ
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  bill : ℕ
  left : ℕ
  price : ℕ
  tiers : Tiers

theorem Good.linearAffine {slope k₀ i' h' k' : ℕ} (hp : 0<p+q)
    (hj : OnLine p q i j k₀) (hh : OnLine p q i' h' k')
    (hi : Biv.allowed (131071+i') i m e) (hd : Biv.allowed (131071+h') j m e)
    (hk : Biv.allowed (131071+k') k₀ m e)
    (h₀ : Good b u a w l m e (δ + slope * i) c i i')
    (h₁ : Good b u a w l m e (δ + slope * k₀) c k₀ k') :
    Good b u a w l m e (δ + slope * j) c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hδ : OnLine p q (δ + slope * i) (δ + slope * j) (δ + slope * k₀) :=
    (OnLine.fixed p q δ).add (hj.scale slope)
  have hr := ((((((ht.right (sizeBox (a-b) (w-u))).add
    (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
    (hδ.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (poleBox a w))
  have hs := (((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
    (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
    (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
  exact hr.below.strict hs hp h₀ h₁

theorem Good.trapezoidAffine {slope : ℕ} (hs : Biv.allowed 131071 j m e)
    (hi : i=131071*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : Good b u a w l m e (δ + slope * i) c i 0)
    (h₁ : Good b u a w l m e (δ + slope * max i (132078*b)) c (max i (132078*b)) 1007)
    (h₂ : Good b u a w l m e (δ + slope * j) c j 0)
    (h₃ : Good b u a w l m e (δ + slope * j) c j 1007)
    (hh : h≤1007) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    Good b u a w l m e (δ + slope * L) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := Good.linearAffine hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := Good.linearAffine hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact Good.linearAffine hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

def Bridge.test (b u n A U i : ℕ) (y : Bridge) :=
  let ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩ := y
  let slope := (q*r*massFast A U + 262144*p - 1) / (262144*p)
  decide (0<r ∧ M≤186 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ U≤A ∧
    (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324 ∧
    Allows b u 0 0 n x ∧ 0<p ∧
    262144*δ+q*(132078*degFast A U)+q*r*(1007*b)*massFast A U ≤
      p*(262144*δ₀)+q*(M*178324*massFast A U)) &&
    o.test b u a w l e x (w/3) (2*w/3) &&
    corner b u a w l m e (δ₀ + slope * i) o.cap i 0 &&
    corner b u a w l m e (δ₀ + slope * max i (132078*b)) o.cap (max i (132078*b)) 1007 &&
    corner b u a w l m e (δ₀ + slope * j) o.cap j 0 &&
    corner b u a w l m e (δ₀ + slope * j) o.cap j 1007 &&
    twinMeterTest b u a w m e A U M r p q δ

theorem Bridge.sound {y : Bridge} (hy : y.test b u n A U i=true) (hh : h≤1007)
    (hl : i≤L) (hr : L≤y.top) (hd : (131071+h)*b≤L) :
    Joined b u n A U L h := by
  rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩
  let slope := (q*r*massFast A U + 262144*p - 1) / (262144*p)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp,hs⟩,ho⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hy
  change L≤j at hr
  have had : Biv.allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hb : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
    unfold limitAt
    omega
  refine ⟨a,w,l,m,e,M,r,p,q,δ,δ₀ + slope * L,x,o,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,ho,
    allowed_down had hr hh,hb,Good.trapezoidAffine had hi hj (corner_sound hw hu h₀)
    (corner_sound hw hu h₁) (corner_sound hw hu h₂) (corner_sound hw hu h₃) hh hl hr hd,hp,?_⟩
  have hdiv : q*r*massFast A U ≤ p*(262144*slope) := by
    have hm' : 0 < 262144*p := by omega
    have h1 : 262144*p*slope + (q*r*massFast A U + 262144*p - 1) % (262144*p) =
        q*r*massFast A U + 262144*p - 1 := Nat.div_add_mod ..
    have h2 := Nat.mod_lt (q*r*massFast A U + 262144*p - 1) hm'
    have h3 : 262144*p*slope = p*(262144*slope) := by ring
    omega
  have hL : q*r*massFast A U * L ≤ p*(262144*(slope*L)) := by
    have hmul := Nat.mul_le_mul_right L hdiv
    have h1 : p*(262144*slope)*L = p*(262144*(slope*L)) := by ring
    omega
  have hsub : M*178324 ≤ (M*178324 - r*(L+1007*b)) + r*(L+1007*b) := by omega
  have hqsub := Nat.mul_le_mul_left q (Nat.mul_le_mul_right (massFast A U) hsub)
  have heq1 : p*(262144*(δ₀ + slope*L)) = p*(262144*δ₀) + p*(262144*(slope*L)) := by ring
  have heq2 : q*(((M*178324 - r*(L+1007*b)) + r*(L+1007*b))*massFast A U) =
      q*((M*178324 - r*(L+1007*b))*massFast A U) + q*r*massFast A U * L + q*r*(1007*b)*massFast A U := by ring
  rw [deg_fast hU,mass_fast hU]
  omega

def bridges (b u n A U j : ℕ) : ℕ → List Bridge → Bool
  | i,[] => decide (j≤ i)
  | i,y::ys => y.test b u n A U i && bridges b u n A U j (y.top+1) ys

theorem bridges.sound {ys : List Bridge} (hy : bridges b u n A U j i ys=true) (hh : h≤1007)
    (hi : i≤L) (hl : L<j) (hd : (131071+h)*b≤L) : Joined b u n A U L h := by
  induction ys generalizing i with
  | nil =>
    rw [bridges,decide_eq_true_eq] at hy
    omega
  | cons y ys ih =>
    rw [bridges,Bool.and_eq_true] at hy
    by_cases hx : L≤y.top
    · exact y.sound hy.1 hh hi hx hd
    exact ih hy.2 (by omega)

def Band (b u n A U i j : ℕ) :=
  ∀ L h, h≤1007 → i≤L → L<j → (131071+h)*b≤L → Joined b u n A U L h

theorem bandOf (ys : List Bridge) (hy : bridges b u n A U j i ys=true) :
    Band b u n A U i j :=
  fun _ _ hh hi hl hd => bridges.sound hy hh hi hl hd

theorem Band.append (s : Band b u n A U i j) (t : Band b u n A U j l) :
    Band b u n A U i l := by
  intro L h hh hi hl hd
  rcases lt_or_ge L j with hj | hj
  · exact s _ _ hh hi hj hd
  exact t _ _ hh hj hl hd

theorem bridged (hy : Band b u n A U (131071*b) j)
    (ht : (A+b≤251 ∧ U+u≤109) ∧ Tests.Below b u (251+b) (109+u) n ∧ (b+u)*178324<j) :
    JointSeed b u n A U :=
  ⟨ht.1,ht.2.1,fun L h hh hd hl => hy L h hh
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩

end Aster71.Contact
