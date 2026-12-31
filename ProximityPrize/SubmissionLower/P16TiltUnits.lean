import ProximityPrize.SubmissionLower.P16TiltCostBounds

section PackP16TiltRank7113
set_option linter.all false
set_option Elab.async false

section UnitTiltRank7113
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D l k q t δ v r A F : ℕ}

/-- Charge each lost unit against one of the last three exponents of an
omitted monomial. The first b positions carry the zero levels, and the
remaining c+d positions carry the positive levels. -/
def roomFor (a w z p R : ℕ) :=
  (forgotten a w z p R).sigma fun x => range (x 1+x 2+x 3)

def place (w z : ℕ) (u : Token) : Token :=
  let x := u.1
  let k := u.2+1
  if levelQ w (x 0) (x 1) (x 2) (x 3) k = 0 then
    ⟨vec (x 0-k) (x 1+k) (x 2) (x 3),u.2⟩
  else
    let y := walk w z (x 0) (x 1) (x 2) (x 3) k
    let C := y.1.2.1
    let D := y.1.2.2
    let b := w-(2*C+3*D)-y.1.1
    ⟨vec y.2.2 b C D,b+(y.2.1-1)⟩

def takeBack (w z : ℕ) (u : Token) : Token :=
  let x := u.1
  if u.2 < x 1 then
    ⟨vec (x 0+(u.2+1)) (x 1-(u.2+1)) (x 2) (x 3),u.2⟩
  else retrace w z (w-(2*x 2+3*x 3)-x 1) (x 2) (x 3) (u.2-x 1+1) (x 0)

theorem placed_vec (hx : (⟨vec i b c d,k⟩ : Token) ∈ vanished a w z p R m) :
    let u := (⟨vec i b c d,k⟩ : Token)
    place w z u ∈ roomFor a w z p R ∧ takeBack w z (place w z u) = u := by
  dsimp only
  by_cases h0 : levelQ w i b c d (k+1) = 0
  · obtain ⟨ha,hw,hz,hp,_,_,_,_,_,hy⟩ := vanish_mem.mp hx
    unfold place
    change (if levelQ w i b c d (k+1) = 0 then _ else _) ∈ _ ∧ _
    simp only [show levelQ w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1) = 0 from h0, h0, if_true]
    change (⟨vec (i-(k+1)) (b+(k+1)) c d,k⟩ : Token) ∈ roomFor a w z p R ∧ _
    rw [roomFor,mem_sigma,forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq,mem_range]
    change (((i-(k+1)+(b+(k+1))+c+d ≤ a ∧ b+(k+1)+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p) ∧
      R < c+2*d) ∧ k < b+(k+1)+c+d) ∧ _
    change R < c+2*d+levelQ w i b c d (k+1)-depthT z c d (levelQ w i b c d (k+1)) at hy
    rw [h0] at hy
    unfold depthT at hy
    unfold levelQ at h0
    refine ⟨by omega,?_⟩
    change (if k < b+(k+1) then (⟨vec (i-(k+1)+(k+1)) (b+(k+1)-(k+1)) c d,k⟩ : Token) else _) = _
    rw [if_pos (by omega),Nat.sub_add_cancel (by omega),Nat.add_sub_cancel]
  have hq : 0 < levelQ w i b c d (k+1) := Nat.pos_of_ne_zero h0
  obtain ⟨ha,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hy⟩ := vanish_mem.mp hx
  let q := levelQ w i b c d (k+1)
  let t := depthT z c d q
  let δ := min (z-d) (q/2)-t
  let B := w-(2*c+3*d)+t-(k+1)
  let C := c+q-t-2*δ
  let D := d+δ
  let v := q-δ
  let r := b+i-(k+1-q)
  have ht : t = min c (min (z-d) (q/2)) := rfl
  have hj : δ = min (z-d) (q/2)-t := rfl
  obtain ⟨jv,tv,qv,cc,dd,vv,pos⟩ := turn_forward (C:=C) (D:=D) (v:=v) ht hj hz rfl rfl rfl
  obtain ⟨ww,pp,kk⟩ := face_forward (B:=B) hw (by omega : 1 ≤ k+1) rfl h₁ h₂ h₃ h₄ hp ht hj cc rfl rfl
  change R < c+2*d+q-t at hy
  have y : R < C+2*D := by unfold D; omega
  have hd : D = d+δ := rfl

  have qk : q ≤ k+1 := by change 3*q ≤ 2*(k+1) at h₁; omega
  obtain ⟨sr,br,ir⟩ := corner_width (r:=r) hw hm (show q = _ from rfl) qk hq rfl rfl rfl
  let b' := w-(2*C+3*D)-B
  have pv := pos hq
  have rev : w-(2*C+3*D)-b'=B := by unfold b';omega
  have degree : r+b'+C+D ≤ a := by
    have hh : k+1-q ≤ i := by unfold q levelQ;omega
    unfold b' r
    omega
  have e : place w z ⟨vec i b c d,k⟩ = ⟨vec r b' C D,b'+(v-1)⟩ := by
    unfold place
    dsimp only
    rw [if_neg (show ¬levelQ w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1) = 0 from h0)]
    rfl
  rw [e]
  constructor
  · rw [roomFor,mem_sigma,forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq,mem_range]
    change ((r+b'+C+D ≤ a ∧ b'+2*C+3*D ≤ w ∧ D ≤ z ∧ C+D ≤ p) ∧
      R < C+2*D) ∧ b'+(v-1) < b'+C+D
    exact ⟨⟨⟨degree,by unfold b';omega,dd,pp⟩,y⟩,by omega⟩
  change (if b'+(v-1) < b' then _ else retrace w z (w-(2*C+3*D)-b') C D (b'+(v-1)-b'+1) r) = _
  rw [if_neg (by omega),rev,show b'+(v-1)-b'+1=v by omega]
  have ci : C+2*δ+t-q=c := by omega
  have di : D-δ=d := by omega
  have ki : w-(2*c+3*d)+t-B=k+1 := by omega
  unfold retrace
  dsimp only
  rw [←jv,←qv,←tv,ci,di,ki,←ir,←br,Nat.add_sub_cancel]

theorem placed {u : Token} (hx : u ∈ vanished a w z p R m) :
    place w z u ∈ roomFor a w z p R ∧ takeBack w z (place w z u) = u := by
  rcases u with ⟨x,k⟩
  have hh := placed_vec (a:=a) (w:=w) (z:=z) (p:=p) (R:=R) (m:=m)
    (i:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (k:=k) (by rw [vec_id];exact hx)
  rwa [vec_id] at hh

theorem lost_le (a w z p R m : ℕ) :
    #(vanished a w z p R m) ≤ ∑ x ∈ forgotten a w z p R,(x 1+x 2+x 3) := by
  have aux : #(vanished a w z p R m) ≤ #(roomFor a w z p R) := by
    refine card_le_card_of_injOn (place w z) (fun x hx => (placed hx).1) ?_
    intro x hx y hy e
    exact (placed hx).2.symm.trans ((congrArg (takeBack w z) e).trans (placed hy).2)
  simpa only [roomFor,card_sigma,card_range] using aux

def capacity (a w z p R n : ℕ) :=
  ∑ x ∈ physical a w z p R,(n-x.degree)

theorem ceiling {n : ℕ} (h : DoubleCut.BalancedC a w z p n) (R : ℕ) :
    flat a w z p R n ≤ capacity a w z p R n := by
  have split : DoubleCut.amount a w z p n + #(vanished a w z p R n) =
      flat a w z p R n + ∑ x ∈ forgotten a w z p R,(n-x 0) := by
    rw [DoubleCut.amount,vanished,card_sigma,←sum_add_distrib,flat,physical,forgotten,
      sum_filter,sum_filter,←sum_add_distrib]
    exact sum_congr rfl fun x _ => per_point x
  have h₁ : Hinge.space a w z p 1 n = capacity a w z p R n +
      ∑ x ∈ forgotten a w z p R,(n-x.degree) := by
    rw [Hinge.space,capacity,physical,forgotten,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [one_mul];split_ifs <;>omega
  have h₂ : (∑ x ∈ forgotten a w z p R,(n-x 0)) =
      (∑ x ∈ forgotten a w z p R,(n-x.degree)) +
      ∑ x ∈ forgotten a w z p R,(x 1+x 2+x 3) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hd := (Hinge.inside.mp (mem_filter.mp hx).1).1
    have hh := h.1
    rw [deg_eq] at hd ⊢
    omega
  have hm := lost_le a w z p R n
  have hn := h.2
  omega

open MvPolynomial Module Koala73.PinePivot16
open Layers Raw Census
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {n L q₀ : ℕ}
  {F G : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
def tag4 (i : Coord) := i.val-1

theorem tag4_eq (x : Shape) : Finsupp.weight tag4 x = x 2+2*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag4,Fin.sum_univ_succ]
  omega

def cell (k : Type) [Field k] (a w z q₀ R : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(physical a w z q₀ R) : Set Shape)).restrictScalars k

theorem member : F ∈ cell k a w z q₀ R ↔ ∀ x ∈ F.support,x ∈ physical a w z q₀ R :=
  mem_restrictSupport_iff (Polynomial k)

theorem caps : F ∈ cell k a w z q₀ R ↔ F ∈ DoubleCut.cell k a w z q₀ ∧ WeightCap tag4 R F := by
  rw [member,DoubleCut.member]
  constructor
  · intro hf
    exact ⟨fun x hx => (mem_filter.mp (hf x hx)).1,fun x hx => by
      rw [tag4_eq];exact (mem_filter.mp (hf x hx)).2⟩
  · rintro ⟨hf,hg⟩
    exact fun x hx => mem_filter.mpr ⟨hf x hx,by rw [←tag4_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ cell k a w z q₀ R) : g F ∈ cell k a w z q₀ R := by
  rw [caps] at hF ⊢
  refine ⟨DoubleCut.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag4_eq,tag4]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    omega

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ cell k a w z q₀ R) :
    normalized α β s₀ F ∈ cell k a w z q₀ R :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (physical a w z q₀ R) g) :
    F ∈ cell k a w z q₀ R :=
  member.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (physical a w z q₀ R) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  DoubleCut.relax (series_mem.mpr fun x hx =>
    ⟨DoubleCut.member.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩)

def area (α β : k) (a w z q₀ R L m : ℕ) : Submodule k (Image α m) :=
  ((Bevel.frame k a w z q₀ L) ⊓ cell k a w z q₀ R).map (channel α β m)

theorem area_le (α β : k) (a w z q₀ R L m : ℕ) :
    area α β a w z q₀ R L m ≤ targets α a w z q₀ R L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  refine Submodule.sum_mem _ fun x hx => mono_tile α β m ?_ _
  obtain ⟨ha,hw,hz,hp,hl⟩ := Bevel.tile.mp (Bevel.member.mp hF.1 x hx)
  exact tile.mpr ⟨ha,hw,hz,hp,(mem_filter.mp (member.mp hF.2 x hx)).2,hl⟩

instance area_finite : Module.Finite k (area α β a w z q₀ R L m) :=
  Module.Finite.of_injective (Submodule.inclusion (area_le ..))
    (Submodule.inclusion_injective _)

theorem area_eq [CharP k 2130706433] (α β : k) (a w z q₀ R L m : ℕ) :
    area α β a w z q₀ R L m = targets α a w z q₀ R L m := by
  apply le_antisymm (area_le ..)
  obtain ⟨s₀⟩ := scales_exist k
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,_⟩ := mem_sigma.mp j.property
  obtain ⟨ha,hw,hz,hp,hr,hl⟩ := tile.mp hx
  refine ⟨liftJet β s₀ (monomial j.val.1 (localX α ^ j.val.2)),⟨?_,?_⟩,
    congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
  · apply Bevel.stable_cap (lift_stable β s₀)
    exact Bevel.member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸
      Bevel.tile.mpr ⟨ha,hw,hz,hp,hl⟩
  · apply stable_cap (lift_stable β s₀)
    exact member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸
      mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,hz,hp⟩,hr⟩

theorem wide (hf : F ∈ cell k a w z q₀ R) : F ∈ Bevel.frame k a w z q₀ (2*a) := by
  apply Bevel.member.mpr
  intro x hx
  obtain ⟨ha,hw,hz,hp⟩ := Hinge.inside.mp (mem_filter.mp (member.mp hf x hx)).1
  refine Bevel.tile.mpr ⟨ha,hw,hz,hp,?_⟩
  rw [deg_eq] at ha ⊢
  omega

abbrev PairedC (k : Type) [Field k] (a w z q₀ R m : ℕ) :=
  seriesSpace k (physical a w z q₀ R) ord × seriesSpace k (physical a w z q₀ R) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z q₀ R m : ℕ) :
    PairedC k a w z q₀ R m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z q₀ R m) :
    registerC α β s₀ a w z q₀ R m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z q₀ R : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z q₀ R m) = capacity a w z q₀ R m := by
  letI : Module.Free k (seriesSpace k (physical a w z q₀ R) ord) := Module.Free.of_divisionRing k (seriesSpace k (physical a w z q₀ R) ord)
  letI : Module.Free k (seriesSpace k (physical a w z q₀ R) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (physical a w z q₀ R) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,capacity]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := Hinge.inside.mp (mem_filter.mp hx).1
  unfold Contact.rest
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z q₀ R : ℕ) (hm : a+2*w ≤ m) :
    capacity a w z q₀ R m ≤ finrank k (area α β a w z q₀ R (2*a) m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z q₀ R m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z q₀ R m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ area α β a w z q₀ R (2*a) m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z q₀ R m v,⟨wide (Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property))),Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property))⟩,rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z q₀ R hm] at h
  exact h

theorem full_charge (hx : x.degree ≤ a) :
    charge w z q₀ R (2*a) m x = released w z q₀ R m x := by
  unfold charge released
  rw [show offset (2*a) x.degree = 0 by unfold offset;omega]
  rfl

theorem full_tile : tiles a w z q₀ R (2*a) = physical a w z q₀ R := by
  ext x
  rw [tile,physical,mem_filter,Hinge.inside,deg_eq]
  omega

theorem full_price : bill a w z q₀ R (2*a) m = flat a w z q₀ R m := by
  rw [bill,full_tile,flat]
  exact sum_congr rfl fun x hx => full_charge (Hinge.inside.mp (mem_filter.mp hx).1).1

def columnListC (α : k) (a w z q₀ R m : ℕ) (j : ↥(keys a w z q₀ R (2*a) m)) :=
  col α m j.val.1 j.val.2
variable [CharP k 2130706433]
theorem free (h : DoubleCut.BalancedC a w z q₀ n) (R : ℕ) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ R n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(keys a w z q₀ R (2*a) n) ≤ finrank k (targets α a w z q₀ R (2*a) n)
  rw [Fintype.card_coe,keys_card,full_price,←area_eq α α]
  exact (ceiling h R).trans (high_lowerC α α z q₀ R h.1)

def liftColumnC (a w z q₀ R : ℕ) (hm : m ≤ n) (j : ↥(keys a w z q₀ R (2*a) m)) :
    ↥(keys a w z q₀ R (2*a) n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < charge w z q₀ R (2*a) n j.val.1
    change j.val.2 < charge w z q₀ R (2*a) m j.val.1 at hh
    have hd := (tile.mp hx).1
    rw [full_charge hd] at hh ⊢
    unfold released Tickets.Fourth.fee at hh ⊢
    omega⟩

theorem column_injC (a w z q₀ R : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z q₀ R hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(keys a w z q₀ R (2*a) m)) :
    columnListC α a w z q₀ R n (liftColumnC a w z q₀ R hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(keys a w z q₀ R (2*a) m) → k)
    (hc : ∑ j, c j • columnListC α a w z q₀ R m j = 0) :
    ∑ j, c j • columnListC α a w z q₀ R n (liftColumnC a w z q₀ R hm j) = 0 := by
  let u (j : ↥(keys a w z q₀ R (2*a) m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem no_slope (h : DoubleCut.BalancedC a w z q₀ n) (R : ℕ) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ R m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((free h R α).comp _ (column_injC a w z q₀ R hm)) c (lift_relationC hm c hc)

abbrev Idx (a w z q₀ R L m : ℕ) := ↥(keys a w z q₀ R L m)
def layer (a w z q₀ R L m q : ℕ) := Finset.univ.filter fun j : Idx a w z q₀ R L m =>
  q = j.val.1.degree

theorem degree_at (j : ↥(layer a w z q₀ R L m q)) : q = j.val.val.1.degree :=
  (mem_filter.mp j.property).2

theorem enough (j : ↥(layer a w z q₀ R L m q)) : offset L q ≤ j.val.val.1 0 := by
  rw [congrArg (offset L) (degree_at j)]
  obtain ⟨_,_,_,_,_,he⟩ := tile.mp (mem_sigma.mp j.val.property).1
  rw [deg_eq] at he ⊢
  unfold offset
  omega

def smaller (j : ↥(layer a w z q₀ R L m q)) :
    ↥(keys a w z q₀ R (2*a) (m-offset L q)) :=
  ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.val.property
    obtain ⟨ha,hw,hd,hc,hr,_⟩ := tile.mp hx
    have he : (drop (offset L q) j.val.val.1).degree ≤ a := by
      rw [deg_eq] at ha ⊢
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
    refine mem_sigma.mpr ⟨?_,?_⟩
    · rw [full_tile]
      refine mem_filter.mpr ⟨Hinge.inside.mpr ⟨he,?_,hd,hc⟩,hr⟩
      rw [ord_eq] at hw ⊢
      exact hw
    rw [mem_range,full_charge he]
    rw [congrArg (offset L) (degree_at j)]
    exact mem_range.mp hi⟩

theorem smaller_inj : Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (R:=R) (L:=L) (m:=m) (q:=q)) := by
  intro i j he
  have hx := drop_inj (enough i) (enough j) (congrArg (fun u => u.val.1) he)
  have ht : i.val.val.2 = j.val.val.2 := congrArg (fun u => u.val.2) he
  exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))

theorem independent (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (R : ℕ) (α : k) (L : ℕ) :
    LinearIndependent k (fun j : Idx a w z q₀ R L m => col α m j.val.1 j.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let f (i : Idx a w z q₀ R L m) := colForm α i.val.1 i.val.2
  let d (i : Idx a w z q₀ R L m) := i.val.1.degree
  have hf (i) : IsHomogeneous (f i) (d i) := by
    rw [show d i = _ from deg_eq i.val.1]
    exact raw_hom ..
  let q := d j
  let I := layer a w z q₀ R L m q
  let v (i : ↥I) := colForm α (smaller i).val.1 (smaller i).val.2
  let b (i : ↥I) := c i.val
  have hs : lineX α ^ m ∣ ∑ i : ↥I, b i • f i.val :=
    cut_rows f d c hf ((project_rows α m c f).mp hc) q
  have hh (i : ↥I) : f i.val = lead α ^ offset L q * v i := drop_form α _ (enough i)
  simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
  have h₀ : lineX α ^ (m-offset L q) ∣ ∑ i, b i • v i := lead_cancel hs
  have hl : LinearIndependent k (fun i : ↥I =>
      columnListC α a w z q₀ R (m-offset L q) (smaller i)) :=
    (no_slope h R ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
  exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem rank (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (R : ℕ) (α β : k) (L : ℕ) :
    finrank k (area α β a w z q₀ R L m) = bill a w z q₀ R L m := by
  rw [area_eq]
  have he := finrank_span_eq_card (independent h hm R α L)
  rw [Fintype.card_coe,keys_card] at he
  exact he

end Pine71.Bevel.Tilt
end
noncomputable section
namespace Pine71.Bevel.Tilt.Ribbon
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ A R : ℕ}
  {x y : Shape} {α β : k}

/-- Keep the homogeneous layers of degree strictly above A and at most n. -/
def band (A n w l q₀ : ℕ) := (Hinge.pool n w l q₀).filter fun x => A < x.degree
theorem in_band : x ∈ band A n w l q₀ ↔
    A < x.degree ∧ x.degree ≤ n ∧ ord x ≤ w ∧ x 3 ≤ l ∧ x 2+x 3 ≤ q₀ := by
  rw [band,mem_filter,Hinge.inside]
  tauto

def labels (A a w l q₀ m : ℕ) :=
  (band A a w l q₀).sigma (fun x => range (Hinge.charge w l q₀ m x))

def price (A a w l q₀ m : ℕ) :=
  ∑ x ∈ band A a w l q₀,Hinge.charge w l q₀ m x

theorem mark_count (A a w l q₀ m : ℕ) : (labels A a w l q₀ m).card = price A a w l q₀ m := by
  simp [labels,card_sigma,price]

def spanCols (α : k) (A a w l q₀ m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(labels A a w l q₀ m) => col α m j.val.1 j.val.2)

instance target_finite : Module.Finite k (spanCols α A a w l q₀ m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem target_bound (α : k) (A a w l q₀ m : ℕ) :
    finrank k (spanCols α A a w l q₀ m) ≤ price A a w l q₀ m := by
  rw [spanCols,←mark_count,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem mark_mem (hx : x ∈ band A a w l q₀) (hi : i < Hinge.charge w l q₀ m x) (α : k) :
    col α m x i ∈ spanCols α A a w l q₀ m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_in (α : k) (h m : ℕ) (ha : A < a+b+c+d ∧ a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) : project α m ((unitJet α).raw h a b c d) ∈ spanCols α A n w l q₀ m := by
  let q := a+b+c+d
  let U := (spanCols α A n w l q₀ m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  have hz : ∀ v, (unitJet α).t^m ∣ v → v ∈ V := by
    intro v hv
    change project α m (homogeneousComponent q v) ∈ spanCols α A n w l q₀ m
    have hh : project α m (homogeneousComponent q v) = 0 := by
      rw [project_zero]
      change lineX α^m ∣ v at hv
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro i
      rw [coeff_homogeneousComponent]
      split
      · exact hv i
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d≤q₀ → h < Tickets.Joint.fee w l q₀ m a b c d →
      (unitJet α).raw h a b c d ∈ V := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ spanCols α A n w l q₀ m
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      exact mark_mem (x:=vec a b c d) (in_band.mpr
        ⟨by rw [deg_eq];exact he ▸ ha.1,by rw [deg_eq];exact he ▸ ha.2,by rw [ord_eq];exact hw,hd,hc⟩) hh α
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ spanCols α A n w l q₀ m at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

def due (w z p R m : ℕ) (x : Shape) : ℤ :=
  (Hinge.charge w z p m x : ℤ) - if x 2+2*x 3 ≤ R then (released w z p R m x : ℤ) else 0

def refund (A n w z p R m : ℕ) : ℤ := ∑ x ∈ band A n w z p,due w z p R m x

def clipped (A n w z p R m : ℕ) :=
  ((band A n w z p).filter fun x => x 2+2*x 3 ≤ R).sigma fun x => range (released w z p R m x)

def attach (hn : n ≤ s) (j : ↥(clipped A n w z p R m)) :
    ↥(keys s w z p R (2*s) m) := ⟨j.val,by
  obtain ⟨hx,ht⟩ := mem_sigma.mp j.property
  obtain ⟨hy,hr⟩ := mem_filter.mp hx
  obtain ⟨_,hd,hw,hz,hp⟩ := in_band.mp hy
  rw [keys,full_tile,mem_sigma,full_charge (hd.trans hn)]
  exact ⟨mem_filter.mpr ⟨Hinge.inside.mpr ⟨hd.trans hn,hw,hz,hp⟩,hr⟩,ht⟩⟩

theorem nonneg [CharP k 2130706433] (α : k) (h : DoubleCut.BalancedC s w z p t)
    (hm : m ≤ t) (hn : n ≤ s) (A R : ℕ) : 0 ≤ refund A n w z p R m := by
  let f (j : ↥(clipped A n w z p R m)) := col α m j.val.1 j.val.2
  have hi : LinearIndependent k f :=
    (no_slope h R hm α).comp (attach hn) (fun _ _ e => by have h₁ := congrArg Subtype.val e; exact Subtype.ext h₁)
  have hs : Submodule.span k (Set.range f) ≤ spanCols α A n w z p m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨hd,ha,hw,hz,hp⟩ := in_band.mp (mem_filter.mp (mem_sigma.mp j.property).1).1
    rw [deg_eq] at hd ha
    rw [ord_eq] at hw
    exact raw_in α _ _ ⟨hd,ha⟩ hw hz hp
  have he := (Submodule.finrank_mono hs).trans (target_bound ..)
  rw [finrank_span_eq_card hi,Fintype.card_coe,clipped,card_sigma] at he
  simp only [card_range,sum_filter,price] at he
  rw [refund]
  simp only [due,sum_sub_distrib]
  apply sub_nonneg.mpr
  exact_mod_cast he

theorem splitting (h : 3*z ≤ w) (A R m : ℕ) :
    (Hinge.bill A w z p m : ℤ) - flat A w z p R m =
      ∑ x ∈ Hinge.pool A w z p,due w z p R m x := by
  rw [Hinge.bill_eq h,flat,physical,sum_filter]
  simp only [due,sum_sub_distrib,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]

theorem difference (h : 3*z ≤ w) (hl : A ≤ n) (R m : ℕ) :
    refund A n w z p R m =
      ((Hinge.bill n w z p m : ℤ) - flat n w z p R m) -
      ((Hinge.bill A w z p m : ℤ) - flat A w z p R m) := by
  rw [splitting h,splitting h,eq_sub_iff_add_eq,refund,band]
  have e : Hinge.pool A w z p = (Hinge.pool n w z p).filter fun x => ¬ A < x.degree := by
    ext x
    rw [mem_filter,Hinge.inside,Hinge.inside]
    omega
  rw [e,sum_filter_add_sum_filter_not]

theorem light (hp : p+1 ≤ R) (hx : x ∈ band A n w z p) (hd : ¬2 ≤ x 3) :
    due w z p R m x ≤ 0 := by
  have hy := (in_band.mp hx).2.2.2.2
  rw [due,if_pos (by omega),sub_nonpos,Int.ofNat_le]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _

theorem shift_due (hr : 4 ≤ R) (hi : q+w ≤ i) (hd : 2 ≤ d) :
    due w z p R m (vec i b c d) =
      due (w-6) (z-2) (p-2) (R-4) (m-q) (vec (i-q) b c (d-2)) := by
  simp only [due,Hinge.charge,Tickets.Joint.fee,Tickets.Joint.saved,
    released,Tickets.Fourth.fee,Tickets.Fourth.saved]
  have ws : w-6-(b+2*c+3*(d-2)) = w-(b+2*c+3*d) := by omega
  have zs : z-2-(d-2) = z-d := by omega
  have ps : p-2-(c+(d-2)) = p-(c+d) := by omega
  have rs : R-4-(c+2*(d-2)) = R-(c+2*d) := by omega
  have cr : c+2*(d-2) ≤ R-4 ↔ c+2*d ≤ R := by omega
  have h₁ : w-(b+2*c+3*d) ≤ i := by omega
  have h₂ : w-(b+2*c+3*d) ≤ i-q := by omega
  change ((m-(i+Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))) : ℕ) : ℤ) -
      (if c+2*d ≤ R then ((m-(i+Tickets.Fourth.capGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d)) (R-(c+2*d))) : ℕ) : ℤ) else 0) =
    ((m-q-(i-q+Tickets.pairedGain (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2)))) : ℕ) : ℤ) -
      (if c+2*(d-2) ≤ R-4 then ((m-q-(i-q+Tickets.Fourth.capGain (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2))) (R-4-(c+2*(d-2)))) : ℕ) : ℤ) else 0)
  rw [ws,zs,ps,rs,gain_tall h₁,gain_tall h₂,tall_gain h₁,tall_gain h₂]
  split_ifs <;> omega

def lower (q : ℕ) (x : Shape) := vec (x 0-q) (x 1) (x 2) (x 3-2)
def raiseBy (q : ℕ) (x : Shape) := vec (x 0+q) (x 1) (x 2) (x 3+2)

theorem shift (ha : q+2*w ≤ A) (hw : 6 ≤ w) (hz : 2 ≤ z) (hp : 2 ≤ p)
    (hr : 4 ≤ R) (hs : p+1 ≤ R) (n m : ℕ) :
    refund A n w z p R m ≤
      refund (A-q-2) (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q) := by
  by_cases h : A ≤ n
  · have hi : ∀ x ∈ band A n w z p,q+w ≤ x 0 := by
      intro x hx
      rw [in_band,ord_eq,deg_eq] at hx
      omega
    unfold refund
    rw [←sum_filter_add_sum_filter_not (band A n w z p) (fun x => 2 ≤ x 3)]
    refine le_trans (add_le_of_nonpos_right (sum_nonpos fun x hx =>
      light hs (mem_filter.mp hx).1 (mem_filter.mp hx).2)) (le_of_eq ?_)
    refine sum_bij' (fun x _ => lower q x) (fun y _ => raiseBy q y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hj := hi x (mem_filter.mp hx).1
      rw [mem_filter,in_band,ord_eq,deg_eq] at hx
      rw [in_band,ord_eq,deg_eq]
      change A-q-2 < x 0-q+x 1+x 2+(x 3-2) ∧ x 0-q+x 1+x 2+(x 3-2) ≤ n-q-2 ∧
        x 1+2*x 2+3*(x 3-2) ≤ w-6 ∧ x 3-2 ≤ z-2 ∧ x 2+(x 3-2) ≤ p-2
      omega
    · intro y hy
      rw [in_band,ord_eq,deg_eq] at hy
      rw [mem_filter,in_band,ord_eq,deg_eq]
      change (A < y 0+q+y 1+y 2+(y 3+2) ∧ y 0+q+y 1+y 2+(y 3+2) ≤ n ∧
        y 1+2*y 2+3*(y 3+2) ≤ w ∧ y 3+2 ≤ z ∧ y 2+(y 3+2) ≤ p) ∧ 2 ≤ y 3+2
      omega
    · intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      have hj := hi x hx
      ext i
      fin_cases i
      · change x 0-q+q = x 0
        omega
      · rfl
      · rfl
      · change x 3-2+2 = x 3
        omega
    · intro y hy
      ext i
      fin_cases i
      · change y 0+q-q = y 0
        omega
      · rfl
      · rfl
      · change y 3+2-2 = y 3
        omega
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact shift_due (b:=x 1) (c:=x 2) hr (hi x hx) hd
  have hempty {a b : ℕ} (hab : b ≤ a) (w z p R m : ℕ) : refund a b w z p R m = 0 := by
    unfold refund
    have e : band a b w z p = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => by rw [in_band] at hx; omega)
    rw [e,sum_empty]
  rw [hempty (le_of_not_ge h),hempty (by omega)]

theorem rim_eq (h : Rim a w z p R m) :
    packed36 w z p R m = 36*((Hinge.bill a w z p m : ℤ)-flat a w z p R m) := by
  have h₁ := balance h
  rw [reindex h] at h₁
  rw [packed_eq]
  have h₂ := delta h
  omega

/-- For small contact orders the uncapped bills can be compared at a
larger degree, where their fourth-cut corrections have closed formulas.
The omitted top layers contribute with the favorable sign. -/
theorem compare [CharP k 2130706433] (α : k)
    (h : DoubleCut.BalancedC s (w-6) (z-2) (p-2) t)
    (hm : m-q ≤ t) (hn : a-q-2 ≤ s)
    (ha : q+2*w ≤ a) (hw : 6 ≤ w) (hz : 2 ≤ z) (hp : 2 ≤ p)
    (hr : 4 ≤ R) (hs : p+1 ≤ R) (hb : q+2 ≤ b)
    (hl : a ≤ n) (h₁ : Rim n w z p R m)
    (h₂ : Rim (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q)) :
    36*((flat a w z p R m : ℤ)-flat (a-b) (w-6) (z-2) (p-2) (R-4) (m-q)) +
        packed36 w z p R m ≤
    36*((Hinge.bill a w z p m : ℤ)-Hinge.bill (a-b) (w-6) (z-2) (p-2) (m-q)) +
        packed36 (w-6) (z-2) (p-2) (R-4) (m-q) := by
  have u := shift ha hw hz hp hr hs n m
  have v := nonneg α h hm hn (a-b) (R-4)
  rw [difference h₁.third hl,difference h₂.third (by omega)] at u
  rw [difference h₂.third (by omega)] at v
  rw [rim_eq h₁,rim_eq h₂]
  omega

def curve (w z p R : ℕ) (m : ℤ) :=
  (m-1)*(m-2)*packed36 w z p R 0 - 2*m*(m-2)*packed36 w z p R 1 + m*(m-1)*packed36 w z p R 2

theorem curve_eq (w z p R m : ℕ) : curve w z p R m = 2*packed36 w z p R m := by
  simp only [curve,packed_eq,rebate2,loss2,plane2,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  unfold credit2
  push_cast
  ring

end Pine71.Bevel.Tilt.Ribbon
end

noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
variable {k : Type} [Field k] {a b w u z l q₀ r₀ J₀ J₁ L s m : ℕ}
  {F G : Form k} {α β : k}

def frame (k : Type) [Field k] (a w z q₀ J₀ L : ℕ) :=
  Bevel.frame k a w z q₀ L ⊓ Tilt.cell k a w z q₀ J₀

theorem member : F ∈ frame k a w z q₀ J₀ L ↔ ∀ x ∈ F.support,x ∈ tiles a w z q₀ J₀ L := by
  rw [frame,Submodule.mem_inf,Bevel.member,Tilt.member]
  simp only [Bevel.tiles,tiles,physical,mem_filter]
  grind

theorem caps : F ∈ frame k a w z q₀ J₀ L ↔ F ∈ Tilt.cell k a w z q₀ J₀ ∧ WeightCap slope L F := by
  rw [frame,Submodule.mem_inf,Bevel.caps,Tilt.caps]
  tauto

theorem product (hF : F ∈ frame k a w z q₀ J₀ L) (hG : G ∈ frame k b u l r₀ J₁ s) :
    F*G ∈ frame k (a+b) (w+u) (z+l) (q₀+r₀) (J₀+J₁) (L+s) := by
  rw [caps,Tilt.caps] at hF hG ⊢
  exact ⟨⟨DoubleCut.product hF.1.1 hG.1.1,hF.1.2.mul hG.1.2⟩,hF.2.mul hG.2⟩

theorem area_bound (α β : k) (a w l q₀ J₀ L m : ℕ) :
    finrank k (area α β a w l q₀ J₀ L m) ≤ bill a w l q₀ J₀ L m :=
  (Submodule.finrank_mono (Tilt.area_le ..)).trans (Tilt.targets_bound ..)
end Pine71.Bevel.Tilt.Four
end
section BevelShadow
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}
def shadowC (H : Form k) (α β : k) (a w z q₀ J₀ L₀ m : ℕ) : Submodule k (Image α m) :=
  (frame k a w z q₀ J₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ J₀ L₀ m : ℕ) :=
  (shadowC H α β a w z q₀ J₀ L₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ frame k b u t₀ r₀ J₁ L₁) (ha : b ≤ a) (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀) :
    shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m ≤ area α β a w z q₀ J₀ L₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ J₀ L₀ m F = 0 ↔
    ∃ G ∈ frame k a w z q₀ J₀ L₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ J₀ L₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ J₀ L₀ m) = finrank k (area α β a w z q₀ J₀ L₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ frame k b u t₀ r₀ J₁ L₁) (ha : b ≤ a)
    (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀) (hp : Precision α β H j) (hB : DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ frame k a w z q₀ J₀ L₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m)) + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j)
      ≤ bill a w z q₀ J₀ L₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m
  have hl : V ≤ (frame k a w z q₀ J₀ L₀).map f := shadow_leC hb ha hw hz hr hJ hL
  have h₁ : Module.Finite k ((frame k a w z q₀ J₀ L₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = bill (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j) from
    (shadow_dimC hp _ _ _ _ _ _ m).trans (Tilt.rank hB hm _ α β _)] at hg
  have h₂ : Module.Finite k ((frame k a w z q₀ J₀ L₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)

end Pine71.Bevel.Tilt.Four
end
end
end BevelShadow

section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}
def stock (k : Type) [Field k] (a w l q₀ J₀ L₀ d n : ℕ) :=
  seriesSpace k (tiles a w l q₀ J₀ L₀) (fun x => n-d*x.degree)

instance stock_finite : Module.Finite k (stock k a w l q₀ J₀ L₀ d n) := space_finite

theorem stock_dim (k : Type) [Field k] (a w l q₀ J₀ L₀ d n : ℕ) :
    finrank k (stock k a w l q₀ J₀ L₀ d n) = volume a w l q₀ J₀ L₀ d n := series_dim ..

theorem stock_mem : F ∈ stock k a w l q₀ J₀ L₀ d n ↔
    ∀ x ∈ F.support,x ∈ tiles a w l q₀ J₀ L₀ ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [stock,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem stock_le : stock k a w l q₀ J₀ L₀ d n ≤ frame k a w l q₀ J₀ L₀ :=
  fun _ hF => member.mpr fun x hx => (stock_mem.mp hF x hx).1

theorem stock_iff (hn : 0<n) :
    F ∈ stock k a w z q₀ J₀ L₀ d n ↔ F ∈ frame k a w z q₀ J₀ L₀ ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨stock_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (stock_mem.mp h x hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp h₁ x hx,(Raw.ceiling d F x hx).trans_lt h₂⟩

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z q₀ J₀ L₀ d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ stock k a w z q₀ J₀ L₀ d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z q₀ J₀ L₀ d n ↔
    F ∈ stock k a w z q₀ J₀ L₀ d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z q₀ J₀ L₀ d n ≤ stock k a w z q₀ J₀ L₀ d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z q₀ J₀ L₀ d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

end

end Pine71.Bevel.Tilt.Four
end
end
end BevelReserve
end UnitTiltRank7113
end PackP16TiltRank7113
