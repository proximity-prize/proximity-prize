import ProximityPrize.SubmissionLower.P16TiltCost7113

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
section BevelPile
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count (a w z q₀ J₀ L₀ : ℕ) := (tiles a w z q₀ J₀ L₀).card
def shelf (k : Type) [Field k] (l a w z q₀ J₀ L₀ : ℕ) := Banner.palette l (frame k a w z q₀ J₀ L₀)
def stack (k : Type) [Field k] (l a w z q₀ J₀ L₀ h : ℕ) := Banner.palette l (stock k a w z q₀ J₀ L₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ J₀ L₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ frame k a w z q₀ J₀ L₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ J₀ L₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ J₀ L₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ J₀ L₀ h ≤ shelf k l a w z q₀ J₀ L₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ J₀ L₀ d n ≤ Contact.physical k a w w d n := by
  intro F hf
  refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx => ⟨?_,(series_mem.mp hf x hx).2⟩)
  exact (mem_filter.mp (series_mem.mp hf x hx).1).1

theorem stack_full : stack k l a w z q₀ J₀ L₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ J₀ L₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (DoubleCut.caps.mp (Tilt.caps.mp (caps.mp hf).1).1).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ J₀ L₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ J₀ L₀ h : ℕ) :
    finrank k (stack k l a w z q₀ J₀ L₀ h)=(l+1)*(h*count a w z q₀ J₀ L₀) := by
  rw [stack,palette_dim,stock_dim,volume]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) (hs : L₀≤L₁) :
    frame k a w z q₀ J₀ L₀ ≤ frame k b w z q₀ J₀ L₁ := by
  intro F hF
  refine member.mpr fun x hx => ?_
  have h := member.mp hF x hx
  rw [tile] at h ⊢
  omega

theorem shelf_product (hF : F ∈ frame k b u r r₀ J₁ L₁) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (J₁+J₀) (L₁+L₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ J₀ L₀ := by
  have hc : cc D ∈ frame k 0 0 0 0 0 0 := caps.mpr ⟨Tilt.caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ J₀ L₀ 0 h ↔ F ∈ frame k a w z q₀ J₀ L₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨stock_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp hF x hx,by simpa using hg x⟩

theorem paint (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ frame k a w z q₀ J₀ L₀) : repaint f F ∈ frame k a w z q₀ J₀ L₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ frame k a w z q₀ J₀ L₀) :
    ∃ G ∈ stock k a w z q₀ J₀ L₀ 0 D.natDegree,∃ R ∈ frame k a w z q₀ J₀ L₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    ∃ Q ∈ stack k l a w z q₀ J₀ L₀ D.natDegree,∃ S ∈ shelf k l a w z q₀ J₀ L₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ J₀ L₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : frame k a w z q₀ J₀ L₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Pine71.Bevel.Tilt.Four
end
end
end BevelPile

section BevelTangent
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var : xx 0 ∈ frame k 1 0 0 0 0 1 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [tile,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ J₀ L₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ J₀ (L₀+1) 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _

theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ J₀ L₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ J₀ (L₀-1) 0 h ∧ (a=0 → F=0) := by
  have ht := Banner.drop_column hh (stock_full hF)
  refine ⟨stock_mem.mpr fun x hx => ?_,ht.2⟩
  have hz : Finsupp.single (0:Coord) 1 + x ∈ (xx 0 * F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hx
  have he := (stock_mem.mp hF _ hz).1
  rw [tile,deg_eq] at he
  have hx' := (phys_mem.mp ht.1 x hx)
  have hy := entry.mp hx'.1
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he
  norm_num at he
  exact ⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by omega,by rw [deg_eq];omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) (hs : L₀≤L₁) : stock k a w z q₀ J₀ L₀ 0 h ≤ stock k b w z q₀ J₀ L₁ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ J₀ L₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ J₀ (L₀+1) h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ J₀ L₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ J₀ (L₀-1) 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ J₀ L₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ J₀ (L₀-1) h ∧ (a=0 → P=0) := by
  refine ⟨in_stack.mpr ⟨?_,fun i => (drop_coeff hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_stack.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_coeff hh hP i).2 ha

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ J₀ L₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ J₀ (L₀+b) h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ J₀ L₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h ∧ (a < b → P=0) := by
  induction b generalizing l a L₀ with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_one hh hP
    obtain ⟨hs,hz⟩ := ih hq
    simp only [Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderCell (k : Type) [Field k] (l a w z q₀ J₀ L₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    stack k l a w z q₀ J₀ L₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD (stack_full hp)).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_many hD hp
    rw [remainderCell]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderCell] at hP
  split at hP
  · rename_i ha
    have hh := raise_many hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _

end Pine71.Bevel.Tilt.Four
end
end
end BevelTangent

section BevelDepth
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ J₀ L₀).map (testPole D b)

def topImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (stack k l a w z q₀ J₀ L₀ D.natDegree).map (testPole D b)

def endImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ J₀ L₀).map (liftPole D b)

theorem decompose (hD : 0 < D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    poleImg D l a w z q₀ J₀ L₀ b=topImg D l a w z q₀ J₀ L₀ b ⊔ endImg D l a w z q₀ J₀ L₀ b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_shelf hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono stack_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,shelf_const D hP,rfl⟩

theorem disjoint (hD : 0 < D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    Disjoint (topImg D l a w z q₀ J₀ L₀ b) (endImg D l a w z q₀ J₀ L₀ b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD (stack_full hP)
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance top_finite : Module.Finite k (topImg D l a w z q₀ J₀ L₀ b) := by
  unfold topImg
  infer_instance

def deficit (l a w z q₀ J₀ L₀ b : ℕ) :=
  if b≤a then (l-b+1)*count (a-b) w z q₀ J₀ (L₀-b) else 0

theorem end_finite (hn : D≠0) (ih : Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b)) :
    Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem end_rank (hn : D≠0) (l a w z q₀ J₀ L₀ b : ℕ) :
    finrank k (endImg D l a w z q₀ J₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ J₀ L₀ b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

theorem base_rank (D : Polynomial k) (l a w z q₀ J₀ L₀ : ℕ) : poleImg D l a w z q₀ J₀ L₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem all_finite (hD : 0<D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b) := by
  induction b with
  | zero => rw [base_rank];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) :=
      end_finite hn ih
    rw [decompose hD]
    exact finite_sup (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1)) top_finite ht

theorem rank_step (hD : 0<D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    finrank k (poleImg D l a w z q₀ J₀ L₀ (b+1))=
      finrank k (topImg D l a w z q₀ J₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ J₀ L₀ b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := all_finite hD l a w z q₀ J₀ L₀ b
  have ht : Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) :=
    end_finite hn hi
  rw [decompose hD]
  have he := @add_dim k _ _ _ _ (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1))
    top_finite ht (disjoint hD l a w z q₀ J₀ L₀ (b+1))
  rw [he]
  exact congrArg (finrank k (topImg D l a w z q₀ J₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ J₀ L₀ b)

theorem top_rank (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (topImg D l a w z q₀ J₀ L₀ b)+D.natDegree*deficit l a w z q₀ J₀ L₀ b =
      D.natDegree*((l+1)*count a w z q₀ J₀ L₀) := by
  have hr := image_kernel (M:=Labels k) (stack k l a w z q₀ J₀ L₀ D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
  change finrank k (topImg D l a w z q₀ J₀ L₀ b)+finrank k (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [deficit,remainderCell]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,stack_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth (hD : 0<D.natDegree) (hb : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (poleImg D l a w z q₀ J₀ L₀ b)+D.natDegree*(∑ j ∈ range b,deficit l a w z q₀ J₀ L₀ (j+1))=
      D.natDegree*(b*((l+1)*count a w z q₀ J₀ L₀)) := by
  induction b with
  | zero => rw [base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      top_rank hD hb hs,ih (by omega)]
    ring

end Pine71.Bevel.Tilt.Four
end
end
end BevelDepth

section BevelExact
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,x.degree
def depth (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,(x 1+x 2+x 3)
def poles (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p J₀ L₀ : ℕ) :
    raise0 v x ∈ tiles (a+v) w z p J₀ (L₀+v) ↔ x ∈ tiles a w z p J₀ L₀ := by
  rw [tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p ∧ x 2+2*x 3≤J₀ ∧
    x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v) ↔ _
  omega

theorem deficit_sum (hj : j<l) (hs : a≤L₀) (w z p : ℕ) :
    deficit l a w z p J₀ L₀ (j+1) = ∑ x ∈ tiles a w z p J₀ L₀,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ tiles (a-(j+1)) w z p J₀ (L₀-(j+1))
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (tiles a w z p J₀ L₀).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (tile.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p J₀ L₀ (j+1))+poles a w z p J₀ L₀+(l+1)*depth a w z p J₀ L₀ =
    (l+1)*degree a w z p J₀ L₀ := by
  have hh : (∑ j ∈ range b,deficit l a w z p J₀ L₀ (j+1)) =
      ∑ x ∈ tiles a w z p J₀ L₀,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=tiles a w z p J₀ L₀)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (tile.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    finrank k (poleImg D l a w z p J₀ L₀ b)+D.natDegree*((l+1)*degree a w z p J₀ L₀)=
    D.natDegree*((l+1)*(b*count a w z p J₀ L₀+depth a w z p J₀ L₀)+poles a w z p J₀ L₀) := by
  rw [←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
  ring

end Pine71.Bevel.Tilt.Four
end
end
end BevelExact
section BevelStore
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ frame k a w z q₀ J₀ L₀) : LC F ∈ shelf k 0 a w z q₀ J₀ L₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) : P*LV ∈ shelf k (l+1) a w z q₀ J₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ J₀ L₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ J₀ L₀ ≤ shelf k (l+1) a w z q₀ J₀ L₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ J₀ L₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ J₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀ J₀ L₀) :
    A.swap l P ∈ shelf k l a w z q₀ J₀ L₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ J₀ L₀ d n : ℕ) :
    n*count a w z q₀ J₀ L₀ ≤ volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ J₀ L₀ : ℕ) :
    n*count a w z q₀ J₀ L₀ = volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans hn)).symm

theorem stretchC (hh : H ∈ frame k c u t₀ r₀ J₁ L₁) (hc : c≤a) (hu : u≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) : LC H*P ∈ shelf k l a w z q₀ J₀ L₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ≤ Banner.palette l (stock k a w z q₀ J₀ L₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) a) ≤
      finrank k (poleImg D l a w z q₀ J₀ L₀ a)+finrank k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ J₀ L₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hJ hL hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅

end Pine71.Bevel.Tilt.Four
end
end
end BevelStore

section BevelCash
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀ J₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+
    h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)

def debitC (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree a w z q₀ J₀ L₀+h*depth a w z q₀ J₀ L₀+262144*δ+c)+h*poles a w z q₀ J₀ L₀

theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ J₀ L₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ J₀ L₀ =
      volume (a-b) w z q₀ J₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ J₀ L₀+L*count (a-b) w z q₀ J₀ L₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

end Pine71.Bevel.Tilt.Four
end
end
end BevelCash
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topTag {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree tag4 F

theorem tag_mul (hf : F≠0) (hg : G≠0) : topTag (F*G)=topTag F+topTag G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topTag (φ T) = topTag T := by
    unfold topTag weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topTag,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ frame k a w z q₀ J₀ L₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ topTag F≤J₀ ∧ topSlope F≤L₀ := by
  rw [caps,Tilt.caps,DoubleCut.caps,Clipped.clipped_box,topPair,topTag,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto

theorem tag_eq_four (he : Clipped.endWeight H = 2) (hp : topPair H = 2) : topTag H = 4 := by
  have hu : topTag H ≤ 4 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight DoubleCut.tag x ≤ topPair H := le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [tag4_eq]
    rw [DoubleCut.tag_eq] at ht
    omega
  have hl : Clipped.endWeight H ≤ topTag H / 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight tag4 x ≤ topTag H := le_sup (f:=Finsupp.weight tag4) hx
    rw [Clipped.tag_eq]
    rw [tag4_eq] at ht
    omega
  omega

def multipleC (H : Form k) (a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :
    finrank k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF : F ∈ stock k a w z q₀ J₀ L₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,tag_mul h₁ h₂,slope_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩ := index_caps G
  have hs := (slope_range G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩

variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (hh : ∀ P ∈ Banner.layer V H l a w d n r,LC H ∣ P) :
    finrank k (Banner.layer V H l a w d n r) ≤ (l+1)*volume (a-H.totalDegree)
      (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) := by
  have he : Banner.layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ hjt hsl (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hjt hsl hv hs)))

theorem sieveCBands {Φ : Type} [Field Φ] [Algebra E Φ] {ρ₀ : Labels k → Polynomial Φ}
    {frame : ℕ → Submodule E Φ} {good : ℕ → ℕ → ℕ → Prop}
    [Module.Finite k V] (hz : faithful H E ρ₀) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (h₀ : Banner.palette l (frame 0)=⊥) (hc : Monotone (fun t => Banner.palette l (frame t)))
    (hf : ∀ t,Module.Finite E (frame t))
    (hm : ∀ t≤w,finrank E (Banner.palette l (frame (t+1)))=finrank E (Banner.palette l (frame t))+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ₀ P ∈ Banner.palette l (frame (w+1)))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ (l+1)*c)
    (hpay : ∀ t ≤ w, Pine71.Swell.Bands (good t) 0 (l+1) (bdr t))
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t ≤ w, ∃ j ≤ l, ∃ r, good t j r ∧ ∃ i ≤ j,
      Banner.Escape (fleet E ρ₀ (Banner.layer V H l a w d n r)) (frame (w+1)) (frame (t+1)) i i :=
  Banner.LabelFleet.sieve hz (hv.trans (palette_mono le_rfl stock_full)) h₀ hc hf hm hV hg hpay
    (fun _ => layer_stopC htop hp₀ hjt hsl hv) hp

end Pine71.Bevel.Tilt.Four
end
end

noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
variable {a b c d w u z p J₀ L s m g h e n Y₀ : ℕ}
variable {x : Shape}
theorem by_row {R : ℕ} (f : ℕ → ℕ → ℕ) (ha : w ≤ a) (hl : 2*w ≤ L) :
    (∑ x ∈ tiles a w z p R L, f x.degree (x 1+x 2+x 3)) =
      ∑ g ∈ range (w+1),
        ∑ j ∈ range (last3 z (min g p) (min R (w-g))+1),
          ∑ _i ∈ range (last2 (min g p) (min R (w-g)) j+1),
            ∑ k ∈ range (last0 a L g+1),f (k+g) g := by
  have e : (∑ x ∈ tiles a w z p R L, f x.degree (x 1+x 2+x 3)) =
      ∑ x ∈ indexBox a w z p R L,f (x.2.2.2+x.1) x.1 := by
    refine sum_bij' (fun x _ => indexOf x) (fun x _ => pointOf x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [tile,ord_eq,deg_eq] at hx
      simp only [indexOf,indexBox,mem_sigma,mem_range,last3,last2,last0]
      omega
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      rw [tile,ord_eq,deg_eq]
      change k+(g-i-j)+i+j ≤ a ∧ (g-i-j)+2*i+3*j ≤ w ∧ j ≤ z ∧ i+j ≤ p ∧
        i+2*j ≤ R ∧ k+(g-i-j)+i+j+((g-i-j)+i+j) ≤ L
      omega
    · intro x hx
      ext i
      fin_cases i
      · rfl
      · change x 1+x 2+x 3-x 2-x 3 = x 1
        omega
      · rfl
      · rfl
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      change (⟨g-i-j+i+j,j,i,k⟩ : Indices) = _
      rw [show g-i-j+i+j = g by omega]
    intro x hx
    rw [deg_eq]
    change f (x 0+x 1+x 2+x 3) (x 1+x 2+x 3) = f (x 0+(x 1+x 2+x 3)) (x 1+x 2+x 3)
    simp only [add_assoc]
  rw [e]
  simp only [indexBox,sum_sigma]


def valueAt (a w z p J₀ c d h e g : ℕ) :=
  let s := a-g
  multiplicity z (min g p) (min J₀ (w-g)) *
    ((s+1)*(c+d*g+h*g) + d*(s*(s+1)/2) + e*(s*(s+1)*(s+2)/6))

theorem by_index (s g c d h e : ℕ) :
    ∑ i ∈ range (s+1),item c d h e (i+g) g =
      (s+1)*(c+d*g+h*g) + d*(s*(s+1)/2) + e*(s*(s+1)*(s+2)/6) := by
  have hs : (∑ i ∈ range (s+1),i) = s*(s+1)/2 := by
    have h₁ := sum_range_id_mul_two (s+1)
    rw [Nat.add_sub_cancel,mul_comm (s+1)] at h₁
    omega
  have hw : (∑ i ∈ range (s+1),(i+1).choose 2) = s*(s+1)*(s+2)/6 := by
    suffices (∑ i ∈ range (s+1),(i+1).choose 2)*6 = s*(s+1)*(s+2) by omega
    clear hs
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ,add_mul,ih]
      have he := pole_twice (s+1)
      push_cast at he
      have hz : 2*((s+1+1).choose 2) = (s+1)*(s+1+1) := by exact_mod_cast he
      rw [show (s+1+1).choose 2*6 = 2*((s+1+1).choose 2)*3 by ring,hz]
      ring
  simp only [item,Nat.add_sub_cancel,mul_add,sum_add_distrib,←mul_sum,hs,hw,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←mul_sum,hs]
  ring

def full (a w z p J₀ c d h e : ℕ) :=
  rectangle (valueAt a w z p J₀ c d h e) (w+1) 256

theorem full_eq (hw : w ≤ a) (z p J₀ c d h e : ℕ) :
    full a w z p J₀ c d h e =
      ∑ x ∈ physical a w z p J₀,item c d h e x.degree (x 1+x 2+x 3) := by
  rw [full,rectangle_eq,←full_tile,by_row _ hw (by omega)]
  refine sum_congr rfl fun g hg => ?_
  have hs : last0 a (2*a) g = a-g := by
    rw [mem_range] at hg
    unfold last0
    omega
  simp only [valueAt,hs,by_index,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←sum_mul,coefficient]

/-- Every slope deletion already meets the fourth cap. -/
theorem removal (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ physical a w z p J₀,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) + sumRows a w (a+w-L) f := by
  have he := loss_eq hf f
  rw [←Bevel.tiles_eq a w z p L] at he
  have hi : (∑ x ∈ physical a w z p J₀,f x.degree (x 1+x 2+x 3)) +
      (∑ x ∈ Bevel.tiles a w z p L,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) +
      ∑ x ∈ Hinge.pool a w z p,f x.degree (x 1+x 2+x 3) := by
    rw [physical,Bevel.tiles,tiles,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
    rw [ord_eq] at hw
    simp only [slope_eq]
    split_ifs <;> omega
  omega

def value (a w z p J₀ L c d h e : ℕ) := full a w z p J₀ c d h e - fastRows a w (a+w-L) c d h e

theorem value_eq (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) (c d h e : ℕ) :
    value a w z p J₀ L c d h e =
      ∑ x ∈ tiles a w z p J₀ L,item c d h e x.degree (x 1+x 2+x 3) := by
  have ha := hf.tall
  rw [value,full_eq (by omega),fastRows_eq hf.tall hf.narrow,removal hf hj,Nat.add_sub_cancel]

theorem count_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    count a w z p J₀ L = value a w z p J₀ L 1 0 0 0 := by
  rw [value_eq hf hj]
  simp only [count,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem degree_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    degree a w z p J₀ L = value a w z p J₀ L 0 1 0 0 := by
  rw [value_eq hf hj]
  simp only [degree,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem depth_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    depth a w z p J₀ L = value a w z p J₀ L 0 0 1 0 := by
  rw [value_eq hf hj]
  simp only [depth,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem poles_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    poles a w z p J₀ L = value a w z p J₀ L 0 0 0 1 := by
  rw [value_eq hf hj]
  simp only [poles,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

end Pine71.Bevel.Tilt.Four
end
end UnitTiltRank7113

section UnitFastTilt107
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt
open Finset Pine71.Swell
variable {a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀ : ℕ}

def reach3 (z h s : ℕ) := min (last3 z h s+1) (s+1-h)
def times2 (h s l r : ℤ) :=
  2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1)

theorem multiplicity2 (z h s : ℕ) :
    2*(multiplicity z h s:ℤ) = times2 h s (last3 z h s) (reach3 z h s) := by
  let l := last3 z h s
  let r := min (l+1) (s+1-h)
  let v (j : ℕ) := last2 h s j+1
  let m := ∑ j ∈ range (l+1),v j
  have hr : r ≤ l+1 := min_le_left ..
  have piece (j : ℕ) (hj : j ∈ range (l+1)) :
      v j + 2*j + (if j < r then s+1 else 0) = s+1 + (if j < r then h+1+j else 0) := by
    rw [mem_range] at hj
    unfold v last2 r l last3 at *
    split <;> omega
  have e := sum_congr (s₁:=range (l+1)) rfl piece
  have filt : (range (l+1)).filter (· < r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _ => s+1),←sum_filter,filt,
    sum_add_distrib (f:=fun _ => h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
  simp only [nsmul_eq_mul] at e
  have p := sum_range_id_mul_two (l+1)
  rw [Nat.add_sub_cancel] at p
  have q := sum_range_id_mul_two r
  have bal : 2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) = 2*l*(l+1)+2*m := by
    have y := Nat.sub_add_cancel hr
    have w := congrArg (fun x => (s+1)*x) y
    unfold m
    zify at e p q w ⊢
    linear_combination -2*e + 2*p - q + 2*w

  rw [← coefficient]
  change 2*(m:ℤ) = times2 h s l r
  have v₀ : r*(r-1)+r = r*r := by
    cases r with
    | zero => simp
    | succ r => simp only [Nat.succ_sub_one];ring
  have e₀ : (↑(r*(r-1)):ℤ) = (r:ℤ)*(r-1) := by
    have e₁ := congrArg (Nat.cast : ℕ → ℤ) v₀
    rw [Nat.cast_add,Nat.cast_mul r r] at e₁
    linear_combination e₁
  have h₀ := congrArg (Nat.cast : ℕ → ℤ) bal
  rw [Nat.cast_add,Nat.cast_add,e₀] at h₀
  push_cast [Nat.cast_sub hr] at h₀
  unfold times2
  linear_combination -h₀

theorem divisors (n : ℕ) :
    2*(n*(n+1)/2) = n*(n+1) ∧ 6*(n*(n+1)*(n+2)/6) = n*(n+1)*(n+2) := by
  suffices h : ∃ x y, n*(n+1)=2*x ∧ n*(n+1)*(n+2)=6*y by
    obtain ⟨x,y,hx,hy⟩ := h
    omega
  induction n with
  | zero => exact ⟨0,0,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy⟩ := ih
    refine ⟨x+n+1,y+x+n+1,?_,?_⟩
    · linear_combination hx
    · linear_combination hy + 3*hx

def times6 (s g c d h e : ℤ) :=
  6*(s+1)*(c+d*g+h*g)+3*d*(s*(s+1))+e*(s*(s+1)*(s+2))

theorem prices6 (s g c d h e : ℕ) :
    6*(↑((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6)):ℤ) =
      times6 s g c d h e := by
  obtain ⟨f,g'⟩ := divisors s
  zify at f g'
  push_cast
  unfold times6
  linear_combination 3*(d:ℤ)*f + (e:ℤ)*g'

namespace Four
def token (a w z p R c d h e g : ℕ) := 12*(valueAt a w z p R c d h e g:ℤ)
theorem token_eq (a w z p R c d h e g : ℕ) :
    let x := min g p
    let y := min R (w-g)
    token a w z p R c d h e g =
      times2 x y (last3 z x y) (reach3 z x y)*times6 (a-g:ℕ) g c d h e := by
  dsimp only [token,valueAt]
  rw [←multiplicity2,←prices6,Nat.cast_mul]
  ring

theorem token_fits {f : ℕ → ℕ}
    (hg : LinearOn n f) (hs : LinearOn n (fun k => a-f k))
    (hx : LinearOn n (fun k => min (f k) p))
    (hy : LinearOn n (fun k => min R (w-f k)))
    (hl : LinearOn n (fun k => last3 z (min (f k) p) (min R (w-f k))))
    (hr : LinearOn n (fun k => reach3 z (min (f k) p) (min R (w-f k))))
    (c d h e : ℕ) : SeriesFit n 5 (fun k => token a w z p R c d h e (f k)) := by
  have fx := hx.fits
  have fy := hy.fits
  have L := hl.fits
  have V := hr.fits
  have S := hs.fits
  have F := hg.fits
  have A := ((((fixed 2).mul (fx.add (fixed 1))).mul V).add (V.mul (V.sub (fixed 1)))).add
    (((fixed 2).mul (fy.add (fixed 1))).mul ((L.add (fixed 1)).sub V))
  have A' := A.sub (((fixed 2).mul L).mul (L.add (fixed 1)))
  have T := S.add (fixed 1)
  have B := (((fixed 6).mul T).mul (((fixed c).add ((fixed d).mul F)).add ((fixed h).mul F))).add
    (((fixed 3).mul (fixed d)).mul (S.mul T))
  have B' := B.add ((fixed e).mul ((S.mul T).mul (S.add (fixed 2))))
  refine (A'.mul B').congr fun k _ => ?_
  exact token_eq ..

def Regular (a w z p R : ℕ) := w ≤ a ∧ R=2*z ∧ z≤p ∧ p≤R ∧ 2*R≤w

def strips (w z p R i j : ℕ) :=
  j≤z ∨ (z≤ i ∧ j≤p) ∨ (p≤ i ∧ j≤w-R) ∨
    (w-R≤ i ∧ j≤w+1-p) ∨ w+1-p≤ i

theorem strip (h₀ : Regular a w z p R) (h₁ : strips w z p R i j) (h₂ : j≤w+1)
    (c d h e : ℕ) :
    fifthPanel (token a w z p R c d h e) i j =
      720*∑ t ∈ Ico i j, token a w z p R c d h e t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rcases h₀ with ⟨ha,hR,hp,hp',hw⟩
  refine token_fits ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
  · exact ⟨↑(i+r),2,fun k _ => by dsimp only;omega⟩
  · refine ⟨↑(a-(i+r)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only
    omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(min (i+r) p),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega

def rapidFull (a w z p R c d h e : ℕ) :=
  let f := token a w z p R c d h e
  (fifthPanel f 0 z + fifthPanel f z p + fifthPanel f p (w-R) +
    fifthPanel f (w-R) (w+1-p) + fifthPanel f (w+1-p) (w+1)).toNat / 8640

theorem rapidFull_eq (h₀ : Regular a w z p R) (c d h e : ℕ) :
    rapidFull a w z p R c d h e = full a w z p R c d h e := by
  obtain ⟨ha,hR,hp,hp',hw⟩ := h₀
  have hs := fun {i j} (hx : strips w z p R i j) (hy : j≤w+1) =>
    strip (show Regular a w z p R from ⟨ha,hR,hp,hp',hw⟩) hx hy c d h e
  dsimp only [rapidFull]
  rw [hs (i:=0) (j:=z) (Or.inl le_rfl) (by omega),
    hs (i:=z) (j:=p) (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)) (by omega),
    hs (i:=p) (j:=w-R) (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))) (by omega),
    hs (i:=w-R) (j:=w+1-p) (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)))) (by omega),
    hs (i:=w+1-p) (j:=w+1) (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) le_rfl]
  repeat rw [←mul_add, sum_Ico_consecutive _ (by omega) (by omega)]
  rw [←range_eq_Ico,full,rectangle_eq]
  simp only [token,←mul_sum,←Nat.cast_sum]
  omega

end Four

def slabAt (m G B Z₀ j : ℕ) :=
  slab36 m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₀-j)+1:ℕ)
theorem slabFits {f : ℕ → ℕ} (hd : LinearOn n (fun k => G+f k))
    (hx : LinearOn n (fun k => B-f k))
    (hn : LinearOn n (fun k => min ((B-f k)/2) (Z₀-f k)+1)) (m : ℕ) :
    SeriesFit n 5 (fun k => slabAt m G B Z₀ (f k)) := by
  have D := hd.fits
  have fx := hx.fits
  have N := hn.fits
  have M := fixed (n:=n) m
  have A := ((((fixed 3).mul M).mul (M.add (fixed 1))).add
    ((fixed 6).mul (D.sq.sub (M.mul D)))).add ((((fixed 3).mul (D.sub M)).mul fx))
  have A' := A.add (fx.mul (((fixed 2).mul fx).add (fixed 1)))
  have W := N.sub (fixed 1)
  have J := fx.add (fixed 1)
  have U := ((fixed 6).mul J).mul A'
  have V := ((fixed 3).mul (((fixed 2).mul A').add
    (J.mul (((fixed 5).mul fx).add (fixed 2))))).mul W
  have H := ((((fixed 18).mul fx).add (fixed 12)).mul W).mul (((fixed 2).mul N).sub (fixed 1))
  have P := ((fixed 24).mul N).mul W.sq
  obtain ⟨q,hq,eq⟩ := N.mul (((U.sub V).add H).sub P)
  exact ⟨q,hq.trans (by decide),eq⟩

theorem slab_panel (hh : j ≤ min B Z₀ + 1)
    (hc : j ≤ 2*Z₀+2-B ∨ 2*Z₀+2-B ≤ i) (m G : ℕ) :
    fifthPanel (slabAt m G B Z₀) i j =
      720*∑ t ∈ Ico i j, slabAt m G B Z₀ t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  refine slabFits ?_ ?_ ?_ _
  · exact ⟨↑(G+(i+r)),2,fun k _ => by dsimp only;omega⟩
  · refine ⟨↑(B-(i+r)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only
    omega
  · rcases hc with hc|hc
    · refine ⟨↑((B-(i+r))/2+1),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega
    · refine ⟨↑(Z₀-(i+r)+1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega

def quick36 (w z p R m : ℕ) :=
  let B := w+z-(2*R+2)
  let Z₀ := p+z-(R+1)
  let n := min B Z₀+1
  let l := min n (2*Z₀+2-B)
  let f := slabAt m (R+1-z) B Z₀
  (fifthPanel f 0 l + fifthPanel f l n) / 720

theorem totalSum (m G B Z₀ n : ℕ) :
    total36 m G B Z₀ n = ∑ j ∈ range n, slabAt m G B Z₀ j := by
  induction n with
  | zero => simp [total36]
  | succ n ih => rw [total36,ih,sum_range_succ];rfl

theorem quick36_eq (w z p R m : ℕ) : quick36 w z p R m = packed36 w z p R m := by
  let B := w+z-(2*R+2)
  let Z₀ := p+z-(R+1)
  let n := min B Z₀+1
  let l := min n (2*Z₀+2-B)
  let f := slabAt m (R+1-z) B Z₀
  change (fifthPanel f 0 l + fifthPanel f l n) / 720 = total36 m (R+1-z) B Z₀ n
  have h : l≤n := min_le_left ..
  rw [slab_panel (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) h (Or.inl (min_le_right ..)),
    slab_panel (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by unfold l;omega),←mul_add,
    sum_Ico_consecutive _ (by omega) h,←range_eq_Ico,totalSum]
  omega

end Pine71.Bevel.Tilt
end
end UnitFastTilt107
end PackP16TiltRank7113
