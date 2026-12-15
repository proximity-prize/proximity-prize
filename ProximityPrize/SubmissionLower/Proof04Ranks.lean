import ProximityPrize.SubmissionLower.Proof04Polar

/-!
Finite-dimensional specialization. In the chosen open, every syzygy of
the special equations is Koszul. If A is that row and B is a comparison
row, B sends ker A into A(ker B). Modulo the latter space the rank of B
can only be smaller. This avoids any separability assumption on the field.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

namespace Koala6979.Proof04
noncomputable section
open Part23 Module Filter Topology
variable {k R S:Type*} [Field k] [CommRing R] [CommRing S]

def tri (f g u:R):=pairIdeal f g ⊔ Ideal.span {u}

private theorem mem_tri (f g u x y z:R):f*x + g*y + u*z ∈ tri f g u:=
  Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,
    Ideal.mem_span_singleton.mpr ⟨x,rfl⟩,_,Ideal.mem_span_singleton.mpr ⟨y,rfl⟩,rfl⟩,
    _,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,rfl⟩

section Specialization
variable [IsDomain S]

private theorem koszul {f g u:S} (hf:f ≠ 0)
    (hg:RegularMod (Ideal.span {f}) g) (hu:RegularMod (pairIdeal f g) u)
    (F G U x y z:S) (h:f*x + g*y + u*z = 0) :
    ∃ a b c,F*a + G*b + U*c = 0 ∧ f*a + g*b + u*c = F*x + G*y + U*z:=by
  have hz:u*z ∈ pairIdeal f g:=by
    have e:u*z = f*(-x) + g*(-y):=by linear_combination h
    rw [e]
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨-x,rfl⟩,_,
      Ideal.mem_span_singleton.mpr ⟨-y,rfl⟩,rfl⟩
  obtain ⟨_,ha,_,hb,he⟩:=Submodule.mem_sup.mp (hu z hz)
  obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hb
  subst z
  have hy:g*(y+u*b) ∈ Ideal.span {f}:=
    Ideal.mem_span_singleton.mpr ⟨-(x+u*a),by linear_combination h⟩
  obtain ⟨r,hr⟩:=Ideal.mem_span_singleton.mp (hg _ hy)
  have hx:x = -u*a - g*r:=by
    apply mul_left_cancel₀ hf
    linear_combination h - g * hr
  refine ⟨U*a + G*r,U*b - F*r,-(F*a + G*b),by ring,?_⟩
  linear_combination -F * hx - G * hr

variable [Algebra k R] [Algebra k S]

private theorem rank_lift {E:Type*} [AddCommGroup E] [Module k E] [Module.Finite k E]
    (A B:E →ₗ[k] R) (D:Submodule k R) [Module.Finite k D]
    (h: ∀ e,A e ∈ D → B e ∈ D) :
    finrank k (LinearMap.range B) ≤ finrank k (LinearMap.range (A.coprod D.subtype)):=by
  let L:=A.coprod D.subtype
  let M:=B.coprod D.subtype
  let x:LinearMap.ker L →ₗ[k] E:=
    (LinearMap.fst k E D).comp (LinearMap.ker L).subtype
  have hx (a:LinearMap.ker L):A (x a) = -(a.val.2:R):=
    eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp a.property)
  let y:= (-B.comp x).codRestrict D fun a =>
    D.neg_mem (h (x a) (by rw [hx]; exact D.neg_mem a.val.2.property))
  let j:LinearMap.ker L →ₗ[k] LinearMap.ker M:=
    (x.prod y).codRestrict _ fun a => LinearMap.mem_ker.mpr (add_neg_cancel (B (x a)))
  have inj:Function.Injective j:=by
    intro a b he
    have h₁:x a = x b:=congrArg (fun w:LinearMap.ker M => w.val.1) he
    apply Subtype.ext
    refine Prod.ext h₁ (Subtype.ext ?_)
    exact neg_injective ((hx a).symm.trans ((congrArg A h₁).trans (hx b)))
  have h₁:=LinearMap.finrank_le_finrank_of_injective inj
  have h₂:=L.finrank_range_add_finrank_ker
  have h₃:=M.finrank_range_add_finrank_ker
  have h₄:LinearMap.range B ≤ LinearMap.range M:=by
    rintro _ ⟨v,rfl⟩
    exact ⟨(v,0),add_zero _⟩
  apply (Submodule.finrank_mono h₄).trans
  change finrank k (LinearMap.range M) ≤ finrank k (LinearMap.range L)
  omega

private theorem rank_relation (I:Ideal R) (V U:Submodule k R)
    [Module.Finite k V] (h:U ≤ V) (hI: ∀ z ∈ U,z ∈ I) :
    sliceRank I V + finrank k U ≤ finrank k V:=by
  let p:= (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict V
  let j:U →ₗ[k] LinearMap.ker p:= (Submodule.inclusion h).codRestrict _ fun x =>
    LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hI x x.property))
  have hj:Function.Injective j:=fun _ _ e =>
    Submodule.inclusion_injective h (congrArg Subtype.val e)
  have hr:=p.finrank_range_add_finrank_ker
  rw [show LinearMap.range p = imageSlice I V from LinearMap.range_domRestrict ..] at hr
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hj)
    (finrank k (imageSlice I V))).trans hr.le

def row (leftSpace middleSpace rightSpace:Submodule k R) (f g u:R): (leftSpace × middleSpace × rightSpace) →ₗ[k] R:=
  ((LinearMap.mulLeft k f).domRestrict leftSpace).coprod
    (((LinearMap.mulLeft k g).domRestrict middleSpace).coprod ((LinearMap.mulLeft k u).domRestrict rightSpace))

private def sliding (ι:R →ₐ[k] S) (V:Submodule k R) (f g u F G U:R) :
    Submodule k R where
  carrier:= {p | p ∈ V ∧ ∃ a b c:S,
    ι F*a + ι G*b + ι U*c = 0 ∧ ι f*a + ι g*b + ι u*c = ι p}
  zero_mem' := ⟨V.zero_mem,0,0,0,by simp,by simp⟩
  add_mem' :=by
    rintro p q ⟨hp,a,b,c,h,h'⟩ ⟨hq,x,y,z,l,l'⟩
    refine ⟨V.add_mem hp hq,a+x,b+y,c+z,?_,?_⟩
    · linear_combination h + l
    · rw [map_add]
      linear_combination h' + l'
  smul_mem' :=by
    rintro d p ⟨hp,a,b,c,h,h'⟩
    refine ⟨V.smul_mem d hp,d • a,d • b,d • c,?_,?_⟩
    · rw [mul_smul_comm,mul_smul_comm,mul_smul_comm,← smul_add,← smul_add,h,smul_zero]
    · rw [mul_smul_comm,mul_smul_comm,mul_smul_comm,← smul_add,← smul_add,h',map_smul]

theorem move_rank (ι:R →ₐ[k] S)
    (leftSpace middleSpace rightSpace V:Submodule k R) [Module.Finite k V] [Module.Finite k leftSpace]
    [Module.Finite k middleSpace] [Module.Finite k rightSpace] (f g u F G U:R)
    (hf:ι f ≠ 0) (hg:RegularMod (Ideal.span {ι f}) (ι g))
    (hu:RegularMod (pairIdeal (ι f) (ι g)) (ι u))
    (hA:LinearMap.range (row leftSpace middleSpace rightSpace f g u) ≤ V)
    (hB:LinearMap.range (row leftSpace middleSpace rightSpace F G U) ≤ V) :
    sliceRank ((tri (ι f) (ι g) (ι u)).comap ι.toRingHom) V +
      finrank k (LinearMap.range (row leftSpace middleSpace rightSpace F G U)) ≤ finrank k V:=by
  let D:=sliding ι V f g u F G U
  let A:=row leftSpace middleSpace rightSpace f g u
  let B:=row leftSpace middleSpace rightSpace F G U
  have hD:D ≤ V:=fun _ h => h.1
  letI:Module.Finite k D:=Module.Finite.of_injective (Submodule.inclusion hD)
    (Submodule.inclusion_injective hD)
  have h (e:leftSpace × middleSpace × rightSpace) (he:A e ∈ D):B e ∈ D:=by
    obtain ⟨_,a,b,c,h₀,h₁⟩:=he
    let x:= (e.1:R)
    let y:= (e.2.1:R)
    let z:= (e.2.2:R)
    change ι f*a + ι g*b + ι u*c = ι (f*x + (g*y + u*z)) at h₁
    simp only [map_add,map_mul] at h₁
    have hz:ι f*(ι x-a) + ι g*(ι y-b) + ι u*(ι z-c) = 0:=by
      linear_combination -h₁
    obtain ⟨r,s,t,hr,he'⟩:=koszul hf hg hu (ι F) (ι G) (ι U) _ _ _ hz
    refine ⟨hB ⟨e,rfl⟩,r,s,t,hr,?_⟩
    change _ = ι (F*x + (G*y + U*z))
    simp only [map_add,map_mul]
    linear_combination he' - h₀
  apply (Nat.add_le_add_left (rank_lift A B D h) _).trans
  apply rank_relation
  · rintro _ ⟨⟨e,d⟩,rfl⟩
    exact V.add_mem (hA ⟨e,rfl⟩) (hD d.property)
  · rintro _ ⟨⟨e,d⟩,rfl⟩
    obtain ⟨_,a,b,c,_,he⟩:=d.property
    change ι (f*e.1.val + (g*e.2.1.val + u*e.2.2.val) + d.val) ∈ tri (ι f) (ι g) (ι u)
    rw [map_add,← he,map_add,map_add,map_mul,map_mul,map_mul,← add_assoc (ι f * _)]
    exact (tri _ _ _).add_mem (mem_tri _ _ _ _ _ _) (mem_tri _ _ _ _ _ _)

end Specialization

section Pull
variable {r s:ℕ} [IsDomain S] [Algebra k S]
variable (W:Weights r s) (ι:Jets k r →ₐ[k] S)

/-- The ideal of the scheme restricted to the chosen open, with multiplicity. -/
def pull (I:Ideal S):=I.comap ι.toRingHom

private theorem copies {I:Ideal S} {f:Jets k r} {a:Caps s}
    (h:RegularMod I (ι f)) (ha:f ∈ W.box k a) (t:Caps s) (m:ℕ) :
    m * sliceRank (pull ι (I ⊔ Ideal.span {ι f})) (W.box k t) ≤
      sliceRank (pull ι (I ⊔ Ideal.span {ι f ^ m})) (W.box k (t + m • a)):=by
  induction m with
  | zero => simp
  | succ m ih =>
    let J:=I ⊔ Ideal.span {ι f ^ (m+1)}
    have hc: (pull ι J).colon {f} = pull ι (I ⊔ Ideal.span {ι f ^ m}):=by
      rw [← h.pow_colon]
      ext x
      rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm x]
      change ι (f*x) ∈ J ↔ ι x ∈ J.colon {ι f}
      rw [map_mul,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm (ι x)]
    have hs:pull ι J ⊔ Ideal.span {f} ≤ pull ι (I ⊔ Ideal.span {ι f}):=by
      apply sup_le
      · exact Ideal.comap_mono (sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr
          (dvd_pow_self _ (Nat.succ_ne_zero m))) _)
      · exact (Ideal.span_singleton_le_iff_mem _).mpr
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (ι f)))
    have step:= (slice_step (pull ι J) f (W.box k (t + m • a))
      (W.box k (t + (m+1) • a)) (fun x hx => by
        rw [succ_nsmul,← add_assoc,add_comm (t + m • a)]
        exact W.mul_box ha hx)).1
    rw [hc] at step
    rw [Nat.succ_mul,Nat.add_comm]
    refine (Nat.add_le_add ?_ ih).trans step
    exact (sliceRank_mono _ (W.box_mono k (show t ≤ t + (m+1) • a from fun i => Nat.le_add_right _ _))).trans
      (sliceRank_antitone hs _)

theorem copies_three {f g u:Jets k r} {a b c:Caps s}
    (hf:ι f ≠ 0) (hg:ι g ≠ 0) (hr:RegularMod (Ideal.span {ι f}) (ι g))
    (hs:RegularMod (pairIdeal (ι f) (ι g)) (ι u))
    (ha:f ∈ W.box k a) (hb:g ∈ W.box k b) (hc:u ∈ W.box k c)
    (t:Caps s) (m:ℕ) :
    m ^ 3 * sliceRank (pull ι (tri (ι f) (ι g) (ι u))) (W.box k t) ≤
      sliceRank (pull ι (tri (ι (f^m)) (ι (g^m)) (ι (u^m)))) (W.box k (t + m • c + m • a + m • b)):=by
  have h₁:=copies W ι hs hc t m
  have rg:RegularMod (Ideal.span {ι f} ⊔ Ideal.span {ι u ^ m}) (ι g):=
    hr.swap_mod (hs.pow m)
  have h₂:=copies W ι rg hb (t + m • c) m
  have rf:=RegularMod.pow_left hg (RegularMod.swap_pair hf hr) m
  have ru:RegularMod (Ideal.span {ι g ^ m} ⊔ Ideal.span {ι f}) (ι u ^ m):=by
    rw [sup_comm]
    exact (hr.raise_mod hs m).pow m
  have h₃:=copies W ι (rf.swap_mod ru) ha (t + m • c + m • b) m
  have rot (x y z:Ideal S):y ⊔ z ⊔ x = x ⊔ y ⊔ z:=by
    rw [sup_comm (y ⊔ z) x,← sup_assoc]
  have flip (x y z:Ideal S):x ⊔ z ⊔ y = x ⊔ y ⊔ z:=by
    rw [sup_assoc,sup_comm z y,← sup_assoc]
  rw [flip (Ideal.span {ι f}) (Ideal.span {ι g}) (Ideal.span {ι u ^ m}),
      flip (Ideal.span {ι f}) (Ideal.span {ι g ^ m}) (Ideal.span {ι u ^ m})] at h₂
  rw [rot (Ideal.span {ι f}) (Ideal.span {ι g ^ m}) (Ideal.span {ι u ^ m}),
      rot (Ideal.span {ι f ^ m}) (Ideal.span {ι g ^ m}) (Ideal.span {ι u ^ m}),
      show t + m • c + m • b + m • a = t + m • c + m • a + m • b by ac_rfl] at h₃
  rw [map_pow,map_pow,map_pow,show m ^ 3 = m * (m * m) by ring,Nat.mul_assoc,
    Nat.mul_assoc m m]
  exact (Nat.mul_le_mul_left m ((Nat.mul_le_mul_left m h₁).trans h₂)).trans h₃

private theorem power_reg {f g u:S} (hf:f ≠ 0)
    (hr:RegularMod (Ideal.span {f}) g) (hs:RegularMod (pairIdeal f g) u)
    (m:ℕ):RegularMod (pairIdeal (f^m) (g^m)) (u^m):=by
  have h₁:=hr.raise_mod hs m
  have h₂:RegularMod (Ideal.span {g^m} ⊔ Ideal.span {f}) u:=by
    rw [sup_comm]
    exact h₁
  have h₃:= (RegularMod.swap_pair hf (hr.pow m)).raise_mod h₂ m
  rw [sup_comm] at h₃
  exact h₃.pow m

end Pull

section Bounds
variable {r s:ℕ} (W:Weights r s)
variable {f g u:Jets k r} {a b c:Caps s}

def counts (a:Caps s):= (W.count a:ℝ)

private theorem rank_sq (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g) (t:Caps s) :
    (finrank k (W.relations f g t a b):ℝ) + sq (counts W) t a b =
      (W.count (t+a+b):ℝ):=by
  let A:= (W.box k (t+b)).map (LinearMap.mulLeft k f)
  let B:= (W.box k (t+a)).map (LinearMap.mulLeft k g)
  have h:=Submodule.finrank_sup_add_finrank_inf_eq A B
  have he:A ⊓ B = (W.box k t).map (LinearMap.mulLeft k (f*g)):=
    W.overlap hf ha hb hr t
  rw [he] at h
  have mul (p:Jets k r) (hp:p ≠ 0) (w:Caps s) :
      finrank k ((W.box k w).map (LinearMap.mulLeft k p)) = W.count w:=
    (Submodule.equivMapOfInjective (LinearMap.mulLeft k p)
      (fun _ _ e => mul_left_cancel₀ hp e) (W.box k w)).finrank_eq.symm.trans (W.rank_box k w)
  change finrank k (W.relations f g t a b) + _ =
    finrank k ((W.box k (t+b)).map (LinearMap.mulLeft k f)) +
      finrank k ((W.box k (t+a)).map (LinearMap.mulLeft k g)) at h
  rw [mul _ (mul_ne_zero hf hg),mul _ hf,mul _ hg] at h
  have h' : (finrank k (W.relations f g t a b):ℝ) + W.count t =
      W.count (t+b) + (W.count (t+a):ℝ):=by exact_mod_cast h
  unfold sq counts
  linarith only [h']

theorem pair_signed (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g) (t:Caps s) (m:ℕ) :
    (m:ℝ)^2 * sliceRank (pairIdeal f g) (W.box k t) ≤
      sq (counts W) t (m • a) (m • b):=by
  have h:=W.pair_power_bound hf hg ha hb hr t m
  have ha' := (W.degrees_pow hf m).trans (congrArg (fun x => m • x) ha)
  have hb' :=W.pow_box hb m
  have hr' := (RegularMod.pow_left hf hr m).pow m
  have e:=W.rank_relations (pow_ne_zero m hf) (pow_ne_zero m hg) ha' hb' hr' t
  have e' :=rank_sq W (pow_ne_zero m hf) (pow_ne_zero m hg) ha' hb' hr' t
  have h' : (finrank k (W.relations (f^m) (g^m) t (m • a) (m • b)):ℝ) +
      (m:ℝ)^2 * sliceRank (pairIdeal f g) (W.box k t) ≤ W.count (t + m • a + m • b):=by
    exact_mod_cast (Nat.add_le_add_left h _).trans e.le
  linarith only [e',h']

def rows (f g u:Jets k r) (t a b c:Caps s):=
  row (W.box k (t+c+b)) (W.box k (t+c+a)) (W.box k (t+a+b)) f g u

private theorem rows_le (ha:f ∈ W.box k a) (hb:g ∈ W.box k b) (hc:u ∈ W.box k c)
    (t:Caps s):LinearMap.range (rows W f g u t a b c) ≤ W.box k (t+c+a+b):=by
  rintro _ ⟨⟨x,y,z⟩,rfl⟩
  refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
  · rw [show t+c+a+b = a+(t+c+b) by ac_rfl]
    exact W.mul_box ha x.property
  · rw [add_comm (t+c+a) b]
    exact W.mul_box hb y.property
  · rw [show t+c+a+b = c+(t+a+b) by ac_rfl]
    exact W.mul_box hc z.property

theorem rank_cube (hf:f ≠ 0) (hg:g ≠ 0) (hu:u ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g) (t:Caps s)
    (h3:W.ThirdRegular f g u t a b c) :
    (W.count (t+c+a+b):ℝ) ≤ finrank k (LinearMap.range (rows W f g u t a b c)) +
      cube (counts W) t a b c:=by
  let A:=W.relations f g (t+c) a b
  let B:= (W.box k (t+a+b)).map (LinearMap.mulLeft k u)
  have si:A ⊓ B ≤ (W.relations f g t a b).map (LinearMap.mulLeft k u):=by
    rintro _ ⟨hx,⟨z,hz,rfl⟩⟩
    exact ⟨z,h3 z hz hx,rfl⟩
  have ss:A ⊔ B ≤ LinearMap.range (rows W f g u t a b c):=by
    intro w hw
    obtain ⟨_,hp,_,⟨z,hz,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hw
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hp
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩),(add_assoc (f*x) (g*y) (u*z)).symm⟩
  have h:=Submodule.finrank_sup_add_finrank_inf_eq A B
  have hB:finrank k B = W.count (t+a+b):=
    (Submodule.equivMapOfInjective (LinearMap.mulLeft k u)
      (fun _ _ e => mul_left_cancel₀ hu e) (W.box k (t+a+b))).finrank_eq.symm.trans (W.rank_box k _)
  rw [hB] at h
  have le:=h.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono ss)
    ((Submodule.finrank_mono si).trans (Submodule.finrank_map_le _ _)))
  have h' : (finrank k (W.relations f g (t+c) a b):ℝ) + W.count (t+a+b) ≤
      finrank k (LinearMap.range (rows W f g u t a b c)) +
      (finrank k (W.relations f g t a b):ℝ):=by exact_mod_cast le
  unfold cube
  linarith only [h',rank_sq W hf hg ha hb hr t,rank_sq W hf hg ha hb hr (t+c)]

end Bounds

/-- Sufficient comparison equations at a single power. They may be
chosen anew at every scale. Only the comparison row needs to have
homogeneous injectivity. -/
def Comparison {r s:ℕ} (W:Weights r s) (k:Type*) [Field k] (t a b c:Caps s) :
    Prop:=
  ∃ F G U:Jets k r,F ≠ 0 ∧ G ≠ 0 ∧ U ≠ 0 ∧ W.degrees F = a ∧
    G ∈ W.box k b ∧ U ∈ W.box k c ∧ RegularMod (Ideal.span {F}) G ∧
    W.ThirdRegular F G U t a b c

theorem triple_signed {r s:ℕ} (W:Weights r s) [IsDomain S] [Algebra k S]
    (ι:Jets k r →ₐ[k] S) {f g u:Jets k r} {a b c:Caps s}
    (hf:ι f ≠ 0) (hg:ι g ≠ 0) (hr:RegularMod (Ideal.span {ι f}) (ι g))
    (hs:RegularMod (pairIdeal (ι f) (ι g)) (ι u))
    (ha:f ∈ W.box k a) (hb:g ∈ W.box k b) (hc:u ∈ W.box k c)
    (t:Caps s) (m:ℕ) (comp:Comparison W k t (m • a) (m • b) (m • c)) :
    (m:ℝ)^3 * sliceRank (pull ι (tri (ι f) (ι g) (ι u))) (W.box k t) ≤
      cube (counts W) t (m • a) (m • b) (m • c):=by
  obtain ⟨F,G,U,hF,hG,hU,hA,hB,hC,hR,h₃⟩:=comp
  have h₁:=copies_three W ι hf hg hr hs ha hb hc t m
  have h₂:=move_rank ι _ _ _ _ (f^m) (g^m) (u^m) F G U
    (by rw [map_pow]; exact pow_ne_zero _ hf)
    (by rw [map_pow,map_pow]; exact (RegularMod.pow_left hf hr m).pow m)
    (by rw [map_pow,map_pow,map_pow]; exact power_reg hf hr hs m)
    (rows_le W (W.pow_box ha m) (W.pow_box hb m) (W.pow_box hc m) t)
    (rows_le W (W.mem_box.mpr hA.le) hB hC t)
  rw [W.rank_box] at h₂
  have h₄:=rank_cube W hF hG hU hA hB hR t h₃
  have h₅: (m:ℝ)^3 * sliceRank (pull ι (tri (ι f) (ι g) (ι u))) (W.box k t) +
      finrank k (LinearMap.range (rows W F G U t (m • a) (m • b) (m • c))) ≤
      W.count (t + m • c + m • a + m • b):=by
    exact_mod_cast (Nat.add_le_add_right h₁ _).trans h₂
  linarith only [h₄,h₅]

section Limit
variable {r s:ℕ} (W:Weights r s)

private theorem sq_counts (t a b:Caps s) :
    Tendsto (fun m:ℕ =>
      sq (counts W) (m • t) (m • a) (m • b) / (m:ℝ)^r) atTop (𝓝 (sq W.vol t a b)):=by
  have h:= ((W.ray_counts (t+a+b)).add (W.ray_counts t)).sub
    ((W.ray_counts (t+b)).add (W.ray_counts (t+a)))
  simpa only [sq,counts,add_div,sub_div,nsmul_add] using h

private theorem cube_counts (t a b c:Caps s) :
    Tendsto (fun m:ℕ =>
      cube (counts W) (m • t) (m • a) (m • b) (m • c) / (m:ℝ)^r) atTop
      (𝓝 (cube W.vol t a b c)):=by
  simpa only [cube,sub_div,nsmul_add] using (sq_counts W (t+c) a b).sub (sq_counts W t a b)

private theorem two_limits [Algebra k R] {F:Slices k R} {I:Ideal R} {d e:ℕ} {B:ℝ}
    (D:ℕ → ℕ → ℝ) (V:ℕ → ℝ)
    (hin: ∀ l,Tendsto (fun m:ℕ => D l m / (m:ℝ)^(e+d)) atTop (𝓝 (V l)))
    (hout:Tendsto (fun l:ℕ => (d.factorial:ℝ)*V l/(l:ℝ)^d) atTop (𝓝 B))
    (start:ℕ) (bound: ∀ l q:ℕ,start < l → 0 < q →
      ((3*q:ℕ):ℝ)^e * H F I (3*q*l) ≤ D l (3*q)) :
    Upper F I d B:=by
  apply upper_of_subsequence
  intro ε hε N
  obtain ⟨l,hl',h₁⟩:= ((eventually_gt_atTop start).and
    ((tendsto_order.mp hout).2 _ (lt_add_of_pos_right _ hε))).exists
  have hl:0 < l:=by omega
  have h₂:= (div_lt_iff₀ (by positivity:0 < (l:ℝ)^d)).mp h₁
  have h₃:= (tendsto_order.mp ((hin l).const_mul (d.factorial:ℝ))).2 _ h₂
  obtain ⟨M,hM⟩:=eventually_atTop.1 h₃
  let q:=M + N + 1
  let m:=3*q
  have hq:0 < q:=by unfold q; omega
  have hm:0 < m:=by unfold m; omega
  have h₄:=hM m (by unfold m q; omega)
  change (d.factorial:ℝ)*(D l m/(m:ℝ)^(e+d)) < (B+ε)*(l:ℝ)^d at h₄
  rw [← mul_div_assoc] at h₄
  have h₅:= (div_lt_iff₀ (by positivity:0 < (m:ℝ)^(e+d))).mp h₄
  refine ⟨m*l,(show N ≤ m by unfold m q; omega).trans (Nat.le_mul_of_pos_right _ hl),?_⟩
  apply le_of_mul_le_mul_left _ (by positivity:0 < (m:ℝ)^e)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (bound l q hl' hq) (Nat.cast_nonneg _)).trans
    (h₅.le.trans (le_of_eq ?_))
  simp only [m,Nat.cast_mul,mul_pow,pow_add]
  ring

theorem pair_upper_explicit {v a b:Caps s} {f g:Jets k r} {d:ℕ} {B:ℝ}
    (hd:r = 2+d) (hv: ∀ i,0 < v i)
    (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g)
    (lead:PairLead d v a b W.vol B):Upper (W.along k v hv) (pairIdeal f g) d B:=by
  refine two_limits (e:=2)
    (fun l m => sq (counts W) (m • (l • v)) (m • a) (m • b))
    (fun l => sq W.vol (l • v) a b) ?_ lead 0 ?_
  · intro l
    simpa only [← hd] using sq_counts W (l • v) a b
  · intro l q _ _
    rw [smul_smul]
    exact pair_signed W hf hg ha hb hr _ _

theorem triple_upper_explicit [IsDomain S] [Algebra k S] (ι:Jets k 5 →ₐ[k] S)
    {v a b c:Caps 3} {f g u:Jets k 5} {B:ℝ} (hv: ∀ i,0 < v i)
    (hf:ι f ≠ 0) (hg:ι g ≠ 0) (hr:RegularMod (Ideal.span {ι f}) (ι g))
    (hs:RegularMod (pairIdeal (ι f) (ι g)) (ι u))
    (ha:f ∈ five.box k a) (hb:g ∈ five.box k b) (hc:u ∈ five.box k c)
    (lead:TripleLead v a b c five.vol B)
    (start:ℕ)
    (comp: ∀ l q:ℕ,start < l → 0 < q → Comparison five k ((3*q*l) • v)
      ((3*q) • a) ((3*q) • b) ((3*q) • c)) :
    Upper (five.along k v hv) (pull ι (tri (ι f) (ι g) (ι u))) 2 B:=by
  refine two_limits (e:=3)
    (fun l m => cube (counts five) (m • (l • v)) (m • a) (m • b) (m • c))
    (fun l => cube five.vol (l • v) a b c) (fun l => cube_counts five _ _ _ _) lead start ?_
  intro l q hl hq
  rw [smul_smul]
  exact triple_signed five ι hf hg hr hs ha hb hc _ _ (comp l q hl hq)

end Limit


end
end Koala6979.Proof04
