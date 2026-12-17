import ProximityPrize.SubmissionLower.Twist91Ranks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial Finset Module
namespace Twisted
variable {k:Type*} [Field k]

namespace Pair91
/- If two maps carry the same quotient relations, compare the rank of the second with the first plus the lifts. -/
section
variable {R:Type*} [CommRing R] [Algebra k R]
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


/-- Move a regular pair by adjoining multiples of the determinant fG−gF. -/
private theorem move [IsDomain R]
    (S₁ S₂ V:Submodule k R) [Module.Finite k S₁] [Module.Finite k S₂] [Module.Finite k V]
    {f g F G:R} (hf:f ≠ 0) (hg:RegularMod (Ideal.span {f}) g)
    (hA:∀ x ∈ S₁, ∀ y ∈ S₂,f*x+g*y ∈ V)
    (hB:∀ x ∈ S₁, ∀ y ∈ S₂,F*x+G*y ∈ V) :
    sliceRank (pairIdeal f g) V +
      finrank k (LinearMap.range (((LinearMap.mulLeft k F).domRestrict S₁).coprod
        ((LinearMap.mulLeft k G).domRestrict S₂))) ≤ finrank k V:=by
  let D:=V ⊓ (Ideal.span {f*G-g*F}).restrictScalars k
  let A:=((LinearMap.mulLeft k f).domRestrict S₁).coprod ((LinearMap.mulLeft k g).domRestrict S₂)
  let B:=((LinearMap.mulLeft k F).domRestrict S₁).coprod ((LinearMap.mulLeft k G).domRestrict S₂)
  have hD:D ≤ V:=inf_le_left
  let :Module.Finite k D:=Module.Finite.of_injective (Submodule.inclusion hD)
    (Submodule.inclusion_injective hD)
  have h (e:S₁ × S₂) (he:A e ∈ D):B e ∈ D:=by
    let x: R:=e.1
    let y: R:=e.2
    obtain ⟨p,hp⟩:=Ideal.mem_span_singleton.mp
      (show f*x+g*y ∈ Ideal.span {f*G-g*F} from he.2)
    have hy:g*(y+p*F) ∈ Ideal.span {f}:=
      Ideal.mem_span_singleton.mpr ⟨p*G-x,by linear_combination hp⟩
    obtain ⟨r,hr⟩:=Ideal.mem_span_singleton.mp (hg _ hy)
    have hx:x=p*G-g*r:=by
      apply mul_left_cancel₀ hf
      linear_combination hp - g*hr
    refine ⟨hB x e.1.property y e.2.property,Ideal.mem_span_singleton.mpr ⟨r,?_⟩⟩
    change F*x+G*y=(f*G-g*F)*r
    linear_combination F*hx + G*hr
  apply (Nat.add_le_add_left (rank_lift A B D h) _).trans
  apply rank_relation
  · rintro _ ⟨⟨e,d⟩,rfl⟩
    exact V.add_mem (hA _ e.1.property _ e.2.property) (hD d.property)
  · rintro _ ⟨⟨e,d⟩,rfl⟩
    obtain ⟨p,hp⟩:=Ideal.mem_span_singleton.mp
      (show d.val ∈ Ideal.span {f*G-g*F} from d.property.2)
    change f*e.1.val + g*e.2.val + d.val ∈ pairIdeal f g
    rw [hp]
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨e.1.val+G*p,rfl⟩,_,
      Ideal.mem_span_singleton.mpr ⟨e.2.val-F*p,rfl⟩,by ring⟩
end

variable {A:Jets k 5} {D:Caps 2} {n:ℕ}

private theorem copies (hA:A ∈ five.box k (box91 D)) {I:Ideal (Jets k 5)}
    {f:Jets k 5} {a:Caps 3} (hr:RegularMod I f)
    (ha:f ∈ five.box k a) (t:Caps 3) (hn:n≤t 2) (m:ℕ) :
    m * sliceRank (I ⊔ Ideal.span {f}) (space A D n t) ≤
      sliceRank (I ⊔ Ideal.span {f ^ m}) (space A D n (t+m • a)):=by
  let V:=fun i:ℕ => space A D n (t+i • a)
  have hv:Monotone V:=by
    intro i j hij
    apply Twisted.mono hA (by simp only [Pi.add_apply];omega)
    intro l
    simp only [Pi.add_apply,nsmul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (a l) hij) _
  have hm (i:ℕ) (x:Jets k 5) (hx:x ∈ V i):f * x ∈ V (i+1):=by
    unfold V
    rw [succ_nsmul,← add_assoc]
    exact act hA (by simp only [Pi.add_apply];omega) ha hx
  simpa only [V,zero_smul,add_zero] using power_copies hr V hv hm m

private theorem copies_two (hA:A ∈ five.box k (box91 D))
    {f g:Jets k 5} {a b:Caps 3} (hf:f ≠ 0)
    (hr:RegularMod (Ideal.span {f}) g)
    (ha:f ∈ five.box k a) (hb:g ∈ five.box k b)
    (t:Caps 3) (hn:n≤t 2) (m:ℕ) :
    m^2 * sliceRank (pairIdeal f g) (space A D n t) ≤
      sliceRank (pairIdeal (f^m) (g^m)) (space A D n (t+m • a+m • b)):=by
  have h1:=copies hA (RegularMod.swap_pair hf hr) ha t hn m
  rw [sup_comm (Ideal.span {g}) (Ideal.span {f}),
    sup_comm (Ideal.span {g}) (Ideal.span {f ^ m})] at h1
  have h2:=copies hA (RegularMod.pow_left hf hr m) hb (t+m • a)
    (n:=n) (by simp only [Pi.add_apply];omega) m
  rw [pow_two,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left m h1).trans h2
private theorem tag_coeff (A:Jets k 5) (n:ℕ) (t:Caps 3) (e:E) (r:k) :
    tag A n t (monomial e r) = monomial e r * A^debt n t (e 4) := by
  have he:monomial e r = r • monomial e (1:k):= by rw [← map_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,tag_mono,smul_mul_assoc]

private theorem tag_mul (A:Jets k 5) (n:ℕ) (t a:Caps 3) {f:Jets k 5} (hf:Clean f a)
    (x:Jets k 5) : tag A n (t+a) (f*x)=f*tag A n t x:=by
  conv_lhs => rw [f.as_sum,x.as_sum]
  conv_rhs => rw [f.as_sum,x.as_sum]
  rw [Finset.sum_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he=>?_
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _=>?_
  have hd:debt n (t+a) ((e+d) 4)=debt n t (d 4):=by
    simp only [debt,Finsupp.add_apply,hf e he,Pi.add_apply];omega
  rw [monomial_mul_monomial,tag_coeff,tag_coeff,←mul_assoc,monomial_mul_monomial,hd]
private theorem rank_sq {r s:ℕ} (W:Weights r s) {f g:Jets k r} {a b:Caps s} (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a)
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

/-- The debt in each clean product depends only on the multiplier. -/
private theorem rank_transfer (hA:A∈five.box k (box91 D)) (hz:A≠0)
    {t a b:Caps 3} {F G:Jets k 5} (hn:n≤t 2)
    (hF:Clean F a) (hG:Clean G b) :
    finrank k ((gauge D).relations F G (face D n t) (face D 0 a) (face D 0 b)) ≤
    finrank k (LinearMap.range (((LinearMap.mulLeft k F).domRestrict (space A D n (t+b))).coprod
      ((LinearMap.mulLeft k G).domRestrict (space A D n (t+a))))) := by
  let V:=(gauge D).relations F G (face D n t) (face D 0 a) (face D 0 b)
  let T:=tag A n (t+a+b)
  refine (Submodule.equivMapOfInjective T (tag_inj hA hz _ _) V).finrank_eq.le.trans ?_
  apply Submodule.finrank_mono
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hp
  have hx':(tag A n (t+b)) x ∈ space A D n (t+b) := by
    refine ⟨x,?_,rfl⟩
    rw [face_add _ _ _ _ hn]
    exact hx
  have hy':(tag A n (t+a)) y ∈ space A D n (t+a) := by
    refine ⟨y,?_,rfl⟩
    rw [face_add _ _ _ _ hn]
    exact hy
  refine ⟨(⟨_,hx'⟩,⟨_,hy'⟩),?_⟩
  change F * tag A n (t+b) x + G * tag A n (t+a) y =
    tag A n (t+a+b) (F*x+G*y)
  rw [←tag_mul _ _ _ _ hF,←tag_mul _ _ _ _ hG,
    show t+b+a=t+a+b by ac_rfl,map_add]

private theorem pair (hA:A ∈ five.box k (box91 D)) (hz:A≠0)
    {f g:Jets k 5} {a b:Caps 3} (hf:f ≠ 0)
    (hr:RegularMod (Ideal.span {f}) g)
    (ha:f ∈ five.box k a) (hb:g ∈ five.box k b)
    (t:Caps 3) (hn:n≤t 2) (m:ℕ)
    (comp:∃ F G:Jets k 5,F≠0 ∧ G≠0 ∧ (gauge D).degrees F=face D 0 (m • a) ∧
      G∈five.box k (m • b) ∧ RegularMod (Ideal.span {F}) G ∧
      Clean F (m • a) ∧ Clean G (m • b)) :
    (m:ℝ)^2 * sliceRank (pairIdeal f g) (space A D n t) ≤
      sq (num D n) t (m • a) (m • b):=by
  obtain ⟨F,G,hF,hG,hFA,hB,hR,f₀,g₀⟩:=comp
  have h₁:=copies_two hA hf hr ha hb t hn m
  have hFmem := (gauge D).mem_box.mpr hFA.le
  rw [plain] at hFmem
  have hAct {x y:Jets k 5} (hx:x∈five.box k (m • a)) (hy:y∈five.box k (m • b)) :
      ∀ p∈space A D n (t+m • b),∀ q∈space A D n (t+m • a),
        x*p+y*q ∈ space A D n (t+m • a+m • b):=by
    intro p hp q hq
    refine Submodule.add_mem _ ?_ ?_
    · rw [show t+m • a+m • b=t+m • b+m • a by ac_rfl]
      exact act hA (by simp only [Pi.add_apply];omega) hx hp
    · exact act hA (by simp only [Pi.add_apply];omega) hy hq
  have h₂:=move _ _ _ (pow_ne_zero m hf) ((RegularMod.pow_left hf hr m).pow m)
    (hAct (five.pow_box ha m) (five.pow_box hb m)) (hAct hFmem hB)
  rw [rank_space hA hz] at h₂
  have h₃:=rank_sq (gauge D) hF hG hFA
    (b:=face D 0 (m • b)) (by rw [plain];exact hB) hR (face D n t)
  have h₄: (m:ℝ)^2 * sliceRank (pairIdeal f g) (space A D n t) +
      finrank k ((gauge D).relations F G (face D n t) (face D 0 (m • a))
        (face D 0 (m • b))) ≤
      (gauge D).count (face D n (t+m • a+m • b)) := by
    exact_mod_cast (Nat.add_le_add h₁ (rank_transfer hA hz hn f₀ g₀)).trans h₂
  have ht:n ≤ (t+m • a) 2 := hn.trans (Nat.le_add_right _ _)
  have he:face D n t + face D 0 (m • a) + face D 0 (m • b) =
      face D n (t+m • a+m • b):=by
    rw [←face_add _ _ _ _ hn,←face_add _ _ _ _ ht]
  rw [he] at h₃
  have eq:sq (num D n) t (m • a) (m • b) =
      sq (counts (gauge D)) (face D n t) (face D 0 (m • a))
        (face D 0 (m • b)) := by
    simp only [sq,num,←face_add D n t _ hn,←face_add D n (t+m • a) _ ht]
  rw [eq]
  linarith only [h₃,h₄]

/-- The second comparison equation can be 1. Its fourth index is zero,
and regularity modulo the graph monomial is then automatic. -/
private theorem graph_comparison (k:Type*) [Field k] {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) :
    ∃ F G:Jets k 5,F≠0 ∧ G≠0 ∧ (gauge (step b j)).degrees F=face (step b j) 0 (6 • graphCap b j) ∧
      G∈five.box k (6 • firstCap b j) ∧ RegularMod (Ideal.span {F}) G ∧
      Clean F (6 • graphCap b j) ∧ Clean G (6 • firstCap b j):=by
  let g:=6*b-2*j
  let h:=2*j-6
  let e:E:=Finsupp.equivFunOnFinite.symm ![g,0,0,h,6]
  have hG:6 • graphCap b j=![g+h+6,3*h+4*6,6]:=by
    funext i
    fin_cases i <;> change 6 * _ = _ <;> simp [graphCap,g,h] <;> omega
  rw [hG]
  refine ⟨monomial e 1,1,?_,one_ne_zero,?_,?_,?_,?_,?_⟩
  · intro hm
    have he:=congrArg (fun p:Jets k 5 => p.coeff e) hm
    simp at he
  · funext i
    rw [Weights.degrees,weightedTotalDegree_monomial _ _ _ one_ne_zero]
    fin_cases i <;> norm_num [gauge,slope,face,e,Finsupp.weight_eq_sum,Fin.sum_univ_five,
      Pi.single_apply,mul_comm] <;> ring
  · apply five.mem_box.mpr
    intro i
    rw [Weights.degrees,show (1:Jets k 5) = monomial 0 1 by rfl,weightedTotalDegree_monomial _ _ _ one_ne_zero]
    simp
  · intro x hx
    simpa only [one_mul] using hx
  · intro d hd
    rw [show d=e from by symm; simpa using hd]
    rfl
  · intro d hd
    rw [show d=0 from by simpa using hd]
    rfl

private theorem decrease {A:Jets k 5} {D:Caps 2} {n:ℕ} {u v:Caps 3}
    {I J:Ideal (Jets k 5)} (hA:A ∈ five.box k (box91 D))
    (h:I ≤ J) (hn:n≤u 2) (hu:u ≤ v):
    sliceRank J (space A D n u) ≤ sliceRank I (space A D n v) :=
  (sliceRank_antitone h (space A D n u)).trans (sliceRank_mono I (Twisted.mono hA hn hu))

end Pair91

/-- Finite-scale pair estimate before passing to the asymptotic price.
Saturation can only lower the rank on the chosen slice. -/
theorem graph_pair_bound91 {b j:ℕ} (hb:2≤b) (hj:3≤j) (hj7:7≤j) (hjb:j≤b+1)
    {A:Jets k 4} (hA:up A ∈ five.box k ![b-2,j-6,0]) (hz:A≠0)
    {f a c:Jets k 4} (hf:Prime f) (hc:c∉Ideal.span {f})
    (hF:up f ∈ five.box k (firstCap b j))
    (hG:graphEq a c ∈ five.box k (graphCap b j)) :
    ∀ N:ℕ,6^2 * (H (chart91 A hb hj) (graphPrime f a c) N : ℝ) ≤
      sq (num (step b j) N) (boost b j N) (6 • graphCap b j) (6 • firstCap b j):=by
  intro N
  have hn:=proper_graph a hc
  have hu:=up_prime hf
  have hgn:graphEq a c ≠ 0:=fun e => hn (e.symm ▸ (Ideal.span {up f}).zero_mem)
  have hr:=RegularMod.of_prime ((Ideal.span_singleton_prime hu.ne_zero).mpr hu) hn
  have ha:up A ∈ five.box k (box91 (step b j)):= hA
  have goal:=Pair91.pair (n:=N) ha (up_ne hz) hgn (RegularMod.swap_pair hu.ne_zero hr) hG hF
    (boost b j N) le_rfl 6 (Pair91.graph_comparison k hj7 hjb)
  have hw:N ≤ (N • graphDirection b j) 2 := by simp [graphDirection]
  have hboost:N • graphDirection b j ≤ boost b j N:=by
    intro i
    fin_cases i <;> simp [graphDirection,boost]
  have hle:pairIdeal (graphEq a c) (up f) ≤ graphPrime f a c:=by
    rw [pairIdeal_swap]
    exact le_sat _ _
  unfold H
  rw [chart91_eq A hb hj hA]
  simp only [Nat.cast_ofNat] at goal
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num: (0:ℝ)≤6^2)) goal
  apply Nat.cast_le.mpr
  exact Pair91.decrease ha hle hw hboost
end Twisted
end
end Koala6979.Proof04

