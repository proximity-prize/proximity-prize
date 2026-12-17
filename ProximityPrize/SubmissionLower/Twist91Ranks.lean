import ProximityPrize.SubmissionLower.Twist91Comp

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

variable {S:Type*} [CommRing S] [IsDomain S] [Algebra k S]
variable {A:Jets k 5} {D:Caps 2} {n:ℕ} (ι:Jets k 5 →ₐ[k] S)
private theorem copies (hA:A∈five.box k (box91 D)) {I:Ideal S} {f:Jets k 5} {a:Caps 3}
    (h:RegularMod I (ι f)) (ha:f ∈ five.box k a) (t:Caps 3) (hn:n≤t 2) (m:ℕ) :
    m * sliceRank (pull ι (I ⊔ Ideal.span {ι f})) (space A D n t) ≤
      sliceRank (pull ι (I ⊔ Ideal.span {ι f ^ m})) (space A D n (t + m • a)):=by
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
    have step:= (slice_step (pull ι J) f (space A D n (t + m • a))
      (space A D n (t + (m+1) • a)) (fun x hx => by
        rw [succ_nsmul,← add_assoc]
        exact act hA (by simp only [Pi.add_apply];omega) ha hx)).1
    rw [hc] at step
    rw [Nat.succ_mul,Nat.add_comm]
    refine (Nat.add_le_add ?_ ih).trans step
    exact (sliceRank_mono _ (Twisted.mono hA hn (show t ≤ t + (m+1) • a from fun i => Nat.le_add_right _ _))).trans
      (sliceRank_antitone hs _)


theorem copies_three (hA:A∈five.box k (box91 D)) {f g u:Jets k 5} {a b c:Caps 3}
    (hf:ι f ≠ 0) (hg:ι g ≠ 0) (hr:RegularMod (Ideal.span {ι f}) (ι g))
    (hs:RegularMod (pairIdeal (ι f) (ι g)) (ι u))
    (ha:f ∈ five.box k a) (hb:g ∈ five.box k b) (hc:u ∈ five.box k c)
    (t:Caps 3) (hn:n≤t 2) (m:ℕ) :
    m ^ 3 * sliceRank (pull ι (tri (ι f) (ι g) (ι u))) (space A D n t) ≤
      sliceRank (pull ι (tri (ι (f^m)) (ι (g^m)) (ι (u^m)))) (space A D n (t + m • c + m • a + m • b)):=by
  have h₁:=copies (n:=n) ι hA hs hc t hn m
  have rg:RegularMod (Ideal.span {ι f} ⊔ Ideal.span {ι u ^ m}) (ι g):=
    hr.swap_mod (hs.pow m)
  have h₂:=copies (n:=n) ι hA rg hb (t + m • c) (by simp only [Pi.add_apply];omega) m
  have rf:=RegularMod.pow_left hg (RegularMod.swap_pair hf hr) m
  have ru:RegularMod (Ideal.span {ι g ^ m} ⊔ Ideal.span {ι f}) (ι u ^ m):=by
    rw [sup_comm]
    exact (hr.raise_mod hs m).pow m
  have h₃:=copies (n:=n) ι hA (rf.swap_mod ru) ha (t + m • c + m • b) (by simp only [Pi.add_apply];omega) m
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

def trows (A:Jets k 5) (D:Caps 2) (n:ℕ) (f g u:Jets k 5) (t a b c:Caps 3) :=
  row (space A D n (t+c+b)) (space A D n (t+c+a)) (space A D n (t+a+b)) f g u

private theorem trows_le (hA:A∈five.box k (box91 D)) {t a b c:Caps 3} {f g u:Jets k 5}
    (hn:n≤t 2) (ha:f ∈ five.box k a) (hb:g∈five.box k b) (hc:u∈five.box k c):
    LinearMap.range (trows A D n f g u t a b c) ≤ space A D n (t+c+a+b):=by
  rintro _ ⟨⟨x,y,z⟩,rfl⟩
  refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
  · rw [show t+c+a+b = t+c+b+a by ac_rfl]
    exact act hA (by simp only [Pi.add_apply];omega) ha x.property
  · exact act hA (by simp only [Pi.add_apply];omega) hb y.property
  · rw [show t+c+a+b = t+a+b+c by ac_rfl]
    exact act hA (by simp only [Pi.add_apply];omega) hc z.property

private theorem eq_face (D:Caps 2) {n:ℕ} (t a b:Caps 3) (hn:n≤t 2) :
    face D n t + face D 0 a + face D 0 b = face D n (t+a+b) := by
  rw [←face_add _ _ _ _ hn,←face_add _ _ _ _ (by simp only [Pi.add_apply];omega)]

private theorem rank_trows (hA:A∈five.box k (box91 D)) (hz:A≠0)
    {t a b c:Caps 3} {f g u:Jets k 5} (hn:n≤t 2)
    (hf:Clean f a) (hg:Clean g b) (hu:Clean u c):
    finrank k (LinearMap.range (rows (gauge D) f g u (face D n t)
      (face D 0 a) (face D 0 b) (face D 0 c))) ≤
    finrank k (LinearMap.range (trows A D n f g u t a b c)) := by
  let V:= LinearMap.range (rows (gauge D) f g u (face D n t)
      (face D 0 a) (face D 0 b) (face D 0 c))
  let T:=tag A n (t+c+a+b)
  refine (Submodule.equivMapOfInjective T (tag_inj hA hz _ _) V).finrank_eq.le.trans ?_
  apply Submodule.finrank_mono
  rintro _ ⟨_,⟨⟨x,y,z⟩,rfl⟩,rfl⟩
  have hx:(tag A n (t+c+b)) x ∈ space A D n (t+c+b) := by
    refine ⟨x,?_,rfl⟩
    rw [←eq_face _ _ _ _ hn]
    exact x.property
  have hy:(tag A n (t+c+a)) y ∈ space A D n (t+c+a) := by
    refine ⟨y,?_,rfl⟩
    rw [←eq_face _ _ _ _ hn]
    exact y.property
  have hu':(tag A n (t+a+b)) z ∈ space A D n (t+a+b) := by
    refine ⟨z,?_,rfl⟩
    rw [←eq_face _ _ _ _ hn]
    exact z.property

  refine ⟨(⟨_,hx⟩,⟨_,hy⟩,⟨_,hu'⟩),?_⟩
  change f * tag A n (t+c+b) x + (g * tag A n (t+c+a) y + u * tag A n (t+a+b) z) =
    tag A n (t+c+a+b) (f*x+(g*y+u*z))
  rw [←tag_mul _ _ _ _ hf,←tag_mul _ _ _ _ hg,←tag_mul _ _ _ _ hu,
    show t+c+b+a=t+c+a+b by ac_rfl,
    show t+a+b+c=t+c+a+b by ac_rfl,map_add,map_add]

def num (D:Caps 2) (n:ℕ) (u:Caps 3):ℝ := counts (gauge D) (face D n u)

theorem triple (hA:A∈five.box k (box91 D)) (hz:A≠0)
    {f g u:Jets k 5} {a b c:Caps 3}
    (hf:ι f ≠ 0) (hg:ι g ≠ 0) (hr:RegularMod (Ideal.span {ι f}) (ι g))
    (hs:RegularMod (pairIdeal (ι f) (ι g)) (ι u))
    (ha:f ∈ five.box k a) (hb:g ∈ five.box k b) (hc:u ∈ five.box k c)
    (t:Caps 3) (hn:n≤t 2) (m:ℕ)
    (comp:Witness k D n t (m • a) (m • b) (m • c)) :
    (m:ℝ)^3 * sliceRank (pull ι (tri (ι f) (ι g) (ι u))) (space A D n t) ≤
      cube (num D n) t (m • a) (m • b) (m • c):=by
  obtain ⟨F,G,U,hF,hG,hU,hFA,hB,hC,hR,h₃,f₀,g₀,u₀⟩:=comp
  have h₁:=copies_three ι hA hf hg hr hs ha hb hc t hn m
  have hFmem := (gauge D).mem_box.mpr hFA.le
  rw [plain] at hFmem
  have h₂:=move_rank ι _ _ _ _ (f^m) (g^m) (u^m) F G U
    (by rw [map_pow]; exact pow_ne_zero _ hf)
    (by rw [map_pow,map_pow]; exact (RegularMod.pow_left hf hr m).pow m)
    (by rw [map_pow,map_pow,map_pow]; exact power_reg hf hr hs m)

    (trows_le hA hn (five.pow_box ha m) (five.pow_box hb m) (five.pow_box hc m))
    (trows_le hA hn hFmem hB hC)
  rw [rank_space hA hz] at h₂
  have h₄:=rank_cube (gauge D) hF hG hU hFA (by rw [plain];exact hB) hR _ h₃
  have h₅: (m:ℝ)^3 * sliceRank (pull ι (tri (ι f) (ι g) (ι u))) (space A D n t) +
      finrank k (LinearMap.range (rows (gauge D) F G U (face D n t) (face D 0 (m • a))
        (face D 0 (m • b)) (face D 0 (m • c)))) ≤
      (gauge D).count (face D n (t+m • c+m • a+m • b)) := by
    exact_mod_cast (Nat.add_le_add h₁ (rank_trows hA hz hn f₀ g₀ u₀)).trans h₂
  have ht:n ≤ (t+m • c) 2 := hn.trans (Nat.le_add_right _ _)
  have he:face D n t + face D 0 (m • c) + face D 0 (m • a) + face D 0 (m • b)
      = face D n (t+m • c+m • a+m • b):= by
    rw [←face_add _ _ _ _ hn,eq_face _ _ _ _ ht]
  rw [he] at h₄
  have eq:
      cube (num D n) t (m • a) (m • b) (m • c)=
      cube (counts (gauge D)) (face D n t) (face D 0 (m • a))
        (face D 0 (m • b)) (face D 0 (m • c)) := by
    simp only [cube,sq,num,←face_add D n t _ hn,←face_add D n (t+m • c) _ ht,

      ←face_add D n (t+m • c+m • a) _ (ht.trans (Nat.le_add_right _ _)),
      ←face_add D n (t+m • a) _ (hn.trans (Nat.le_add_right _ _))]
  rw [eq]
  linarith only [h₄,h₅]














end Twisted

end
end Koala6979.Proof04

