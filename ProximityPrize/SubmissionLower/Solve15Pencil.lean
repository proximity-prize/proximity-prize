import ProximityPrize.SubmissionLower.Port79_23

/-! Simultaneous local minima without smoothness assumptions. The key
argument applies to a pencil on any module of finite colength. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve15
noncomputable section
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step cycleLength_pos
  cycleLength_eq_zero_of_not_le cycleLength_self)
open Filter Finset
open scoped Classical

variable {k R:Type*} [Field k] [CommRing R] [Algebra k R]
variable {M A B:Ideal R} [M.IsPrime]

abbrev cut (A:Ideal R) (y:R):=A ⊔ Ideal.span {y}

theorem cut_le {x:R}:cut A x ≤ B ↔ A ≤ B ∧ x ∈ B:=by
  simp only [cut,sup_le_iff,Ideal.span_singleton_le_iff_mem]

theorem here (A:Ideal R) (x:R):x ∈ cut A x:=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem len_anti (M:Ideal R) [M.IsPrime] (h:A ≤ B) :
    cycleLength B M ≤ cycleLength A M:=by
  let i:=algebraMap R (Localization.AtPrime M)
  exact Module.length_le_of_surjective (Submodule.factor (show A.map i ≤ B.map i from Ideal.map_mono h))
    (Submodule.factor_surjective _)

theorem pow_drop (A:Ideal R) (x:R) (n:ℕ) :
    cut (cut A (x^(n+1))) x = cut A x:=by
  unfold cut
  rw [sup_assoc,sup_eq_right.mpr
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self x (Nat.succ_ne_zero n)))]

theorem len_power (M:Ideal R) [M.IsPrime] (A:Ideal R) (x:R) (n:ℕ) :
    cycleLength (cut A (x^n)) M ≤ (n:ℕ∞)*cycleLength (cut A x) M:=by
  induction n with
  | zero =>
    rw [pow_zero,cycleLength_eq_zero_of_not_le (show ¬ cut A 1 ≤ M by
      intro h
      exact (inferInstance:M.IsPrime).ne_top (M.eq_top_of_isUnit_mem (h (here _ _)) isUnit_one))]
    exact bot_le
  | succ n ih =>
    have h:cut A (x^n) ≤ (cut A (x^(n+1))).colon {x}:=by
      apply cut_le.mpr
      refine ⟨le_sup_left.trans Ideal.le_colon,?_⟩
      rw [Submodule.mem_colon_singleton,smul_eq_mul,← pow_succ]
      exact here _ _
    rw [cycleLength_step _ M x,show cut A (x^(n+1)) ⊔ Ideal.span {x} = cut A x from
      pow_drop A x n,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((len_anti M h).trans ih) le_rfl

/-- If a truncated section has length below the truncation index,
the truncation did not remove any length. -/
theorem untruncate (M:Ideal R) [M.IsPrime] (A:Ideal R) (x:R) (n:ℕ)
    (hx:x ∈ M) (h:cycleLength (cut A (x^n)) M < (n:ℕ∞)) :
    cycleLength A M = cycleLength (cut A (x^n)) M:=by
  suffices stop: ¬ A.colon {x^n} ≤ M by
    rw [cycleLength_step A M (x^n),cycleLength_eq_zero_of_not_le stop,zero_add]
  intro hn
  apply h.not_ge
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' :A.colon {x^n} ≤ M:=by
      intro t ht
      apply hn
      rw [Submodule.mem_colon_singleton,smul_eq_mul,pow_succ,← mul_assoc]
      exact A.mul_mem_right _ (Submodule.mem_colon_singleton.mp ht)
    have hc: (cut A (x^(n+1))).colon {x^n} ≤ M:=by
      intro t ht
      rw [Submodule.mem_colon_singleton,smul_eq_mul] at ht
      obtain ⟨u,hu,v,hv,eq⟩:=Submodule.mem_sup.mp ht
      obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton.mp hv
      have htx:t - x*r ∈ A.colon {x^n}:=by
        rw [Submodule.mem_colon_singleton,smul_eq_mul,sub_mul,← eq,
          show x*r*x^n=x^(n+1)*r by ring,add_sub_cancel_right]
        exact hu
      simpa only [sub_add_cancel] using M.add_mem (hn' htx) (M.mul_mem_right r hx)
    have eq:cut (cut A (x^(n+1))) (x^n) = cut A (x^n):=by
      unfold cut
      rw [sup_assoc,sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow _ (Nat.le_succ n)))]
    rw [cycleLength_step _ M (x^n),show _ ⊔ Ideal.span {x^n} = _ from eq,Nat.cast_succ,add_comm (n:ℕ∞)]
    exact add_le_add (cycleLength_pos hc) (ih hn')

variable [IsNoetherianRing R]

theorem wt_eq (V:Part23.Slices k R) (h:A.IsMinimalPrime M) :
    (cycleWeight A M:ℕ∞) = cycleLength A M:=by
  simp only [cycleWeight,dite_eq_left h.isPrime]
  exact ENat.natCast_toNat ((Part23.prime_filtration V A ∅ (by simp)).1 M h)

def pencil (y z:R) (a:k):=y + algebraMap k R a * z

private theorem both_in {y z:R} {a b:k} (h:a ≠ b) {t:R}
    (ha:t*pencil y z a ∈ A) (hb:t*pencil y z b ∈ A) :
    t*y ∈ A ∧ t*z ∈ A:=by
  have hz:t*z ∈ A:=by
    apply (A.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map
      (algebraMap k R))).mp
    rw [map_sub,show (algebraMap k R a-algebraMap k R b)*(t*z) =
        t*pencil y z a - t*pencil y z b by unfold pencil; ring]
    exact A.sub_mem ha hb
  refine ⟨?_,hz⟩
  rw [show t*y = t*pencil y z a - algebraMap k R a * (t*z) by unfold pencil; ring]
  exact A.sub_mem ha (A.mul_mem_left _ hz)

private def part (J K:Ideal R) (p:R):Ideal R where
  carrier:= {x | ∃ t ∈ K,x - t*p ∈ J}
  zero_mem' := ⟨0,K.zero_mem,by simp⟩
  add_mem' :=by
    rintro x y ⟨t,ht,e⟩ ⟨u,hu,d⟩
    refine ⟨t+u,K.add_mem ht hu,?_⟩
    rw [show x+y-(t+u)*p=(x-t*p)+(y-u*p) by ring]
    exact J.add_mem e d
  smul_mem' :=by
    rintro a x ⟨t,ht,e⟩
    refine ⟨a*t,K.mul_mem_left _ ht,?_⟩
    rw [smul_eq_mul,mul_assoc,← mul_sub]
    exact J.mul_mem_left _ e

private theorem part_base (J K:Ideal R) (p:R):J ≤ part J K p:=
  fun _ h => ⟨0,K.zero_mem,by simpa using h⟩

private theorem part_mono (J:Ideal R) (p:R) (h:A ≤ B):part J A p ≤ part J B p:=
  fun _ ⟨t,ht,e⟩ => ⟨t,h ht,e⟩

private def imagesWithin (J K:Ideal R) (y z p:R):=
  K ≤ (part J K p).colon {y} ∧ K ≤ (part J K p).colon {z}

/-- Enlarge K by pencil kernels. The images of K by both y and z
are in the pencil image of K away from finitely many scalars. -/
private theorem common_span (F:Type*) [Field F] [Algebra F R] (J:Ideal R) (y z:R) :
    ∃ K:Ideal R,∀ᶠ a:F in cofinite,
      J.colon {pencil y z a} ≤ K ∧ imagesWithin J K y z (pencil y z a):=by
  suffices aux: ∀ K:Ideal R,
      (∀ᶠ a:F in cofinite,imagesWithin J K y z (pencil y z a)) →
      ∃ L:Ideal R,∀ᶠ a:F in cofinite,
        J.colon {pencil y z a} ≤ L ∧ imagesWithin J L y z (pencil y z a) from
    aux ⊥ (Eventually.of_forall fun _ => ⟨bot_le,bot_le⟩)
  intro K
  induction K using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h K ih =>
    intro hk
    by_cases covered: ∀ a:F,J.colon {pencil y z a} ≤ K
    · exact ⟨K,hk.mono (fun a h => ⟨covered a,h⟩)⟩
    push Not at covered
    obtain ⟨b,hb⟩:=covered
    let L:=K ⊔ J.colon {pencil y z b}
    refine ih L (lt_of_le_not_ge le_sup_left (fun he => hb (le_sup_right.trans he))) ?_
    have off: ∀ᶠ a:F in cofinite,a ≠ b:= (Set.finite_singleton b).compl_mem_cofinite
    filter_upwards [hk,off] with a ha hne
    let D:=part J L (pencil y z a)
    have hm:part J K (pencil y z a) ≤ D:=part_mono _ _ le_sup_left
    have both (t:R) (ht:t ∈ J.colon {pencil y z b}):t*y ∈ D ∧ t*z ∈ D:=
      both_in (A:=D) (t:=t) (y:=y) (z:=z) hne ⟨t,Ideal.mem_sup_right ht,by simp⟩
        (part_base J L _ (Submodule.mem_colon_singleton.mp ht))
    refine ⟨sup_le ?_ (fun t ht => Submodule.mem_colon_singleton.mpr (both t ht).1),
      sup_le ?_ (fun t ht => Submodule.mem_colon_singleton.mpr (both t ht).2)⟩
    · exact fun t ht => Submodule.mem_colon_singleton.mpr
        (hm (Submodule.mem_colon_singleton.mp (ha.1 ht)))
    · exact fun t ht => Submodule.mem_colon_singleton.mpr
        (hm (Submodule.mem_colon_singleton.mp (ha.2 ht)))

private theorem compare_pencil (M:Ideal R) [M.IsPrime] {J K:Ideal R} {p w:R}
    (hj:cycleLength J M ≠ ⊤) (hc:J.colon {p} ≤ K)
    (hw:K ≤ (part J K p).colon {w}) :
    cycleLength (cut J p) M ≤ cycleLength (cut J w) M:=by
  let D:=part J K p
  have hd:D ≤ cut J p:=by
    rintro x ⟨t,ht,e⟩
    simpa only [sub_add_cancel] using (cut J p).add_mem (Ideal.mem_sup_left e)
      ((cut J p).mul_mem_left t (here _ _))
  have eq:D ⊔ Ideal.span {p} = cut J p:=
    le_antisymm (sup_le hd le_sup_right) (sup_le_sup (part_base J K p) le_rfl)
  have hdc:D.colon {p} ≤ K:=by
    intro t ht
    rw [Submodule.mem_colon_singleton,smul_eq_mul] at ht
    obtain ⟨d,hd',e⟩:=ht
    have htd:t-d ∈ J.colon {p}:=by
      rw [Submodule.mem_colon_singleton,smul_eq_mul,sub_mul]
      exact e
    simpa only [sub_add_cancel] using K.add_mem (hc htd) hd'
  have hf:cycleLength (D.colon {p}) M ≠ ⊤ :=
    ((len_anti M (show J ≤ D.colon {p} from (part_base J K p).trans Ideal.le_colon)).trans_lt
      (lt_top_iff_ne_top.mpr hj)).ne
  apply (ENat.add_le_add_iff_left hf).mp
  calc
    _ = cycleLength D M:=by rw [← eq]; exact (cycleLength_step D M p).symm
    _ = _:=cycleLength_step D M w
    _ ≤ _:=add_le_add (len_anti M (hdc.trans hw)) (len_anti M (sup_le_sup (part_base J K p) le_rfl))

theorem generic_length (M:Ideal R) [M.IsPrime] {Z₀:Ideal R} {y z t:R}
    (ht:t ∈ M) (ht' :t = y ∨ t = z)
    {m:ℕ} (hm:cycleLength (cut Z₀ t) M = m) :
    ∀ᶠ a:k in cofinite,cycleLength (cut Z₀ (pencil y z a)) M ≤ m:=by
  let J:=cut Z₀ (t^(m+1))
  have hj:cycleLength J M ≠ ⊤ :=by
    apply ne_of_lt
    refine (len_power M Z₀ t (m+1)).trans_lt ?_
    rw [hm,← Nat.cast_mul]
    exact lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _)
  obtain ⟨K,hK⟩:=common_span k J y z
  filter_upwards [hK] with a ha
  have h:cycleLength (cut J (pencil y z a)) M ≤ cycleLength (cut J t) M:=
    compare_pencil M hj ha.1 (ht'.elim (fun e => e.symm ▸ ha.2.1) (fun e => e.symm ▸ ha.2.2))
  rw [show cut J t = cut Z₀ t from pow_drop Z₀ t m,hm] at h
  have e:cut J (pencil y z a) = cut (cut Z₀ (pencil y z a)) (t^(m+1)):=
    sup_right_comm _ _ _
  rw [e] at h
  rwa [untruncate M _ t (m+1) ht (h.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self m)))]

/-- Take one section minimizing local length on all the listed curves. -/
theorem common_minimum (V:Part23.Slices k R) [Infinite k] (M:Ideal R) [M.IsPrime]
    (T:Finset (Ideal R)) (ex: ∀ Z₀ ∈ T,Z₀ < M)
    (proper: ∀ Z₀ ∈ T,∀ t ∈ M,t ∉ Z₀ → (cut Z₀ t).IsMinimalPrime M) :
    ∃ y ∈ M,∀ Z₀ ∈ T,y ∉ Z₀ ∧ ∀ t ∈ M,t ∉ Z₀ →
      cycleWeight (cut Z₀ y) M ≤ cycleWeight (cut Z₀ t) M:=by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,M.zero_mem,by simp⟩
  | @insert Z₀ T hZ ih =>
    have sub:T ⊆ insert Z₀ T:=subset_insert _ _
    obtain ⟨y,hy,h⟩:=ih (fun Q hq => ex Q (sub hq)) (fun Q hq => proper Q (sub hq))
    have hZ' :=mem_insert_self Z₀ T
    let E:=fun m:ℕ => ∃ t ∈ M,t ∉ Z₀ ∧ cycleWeight (cut Z₀ t) M = m
    have ne: ∃ m,E m:=by
      obtain ⟨t,ht,ht'⟩:=SetLike.exists_of_lt (ex Z₀ hZ')
      exact ⟨_,t,ht,ht',rfl⟩
    obtain ⟨z,hz,hz',ez⟩:=Nat.find_spec ne
    let t (Q:Ideal R):=if Q = Z₀ then z else y
    have ht (Q) (hq:Q ∈ insert Z₀ T) :
        t Q ∈ M ∧ t Q ∉ Q ∧ ∀ u ∈ M,u ∉ Q →
          cycleWeight (cut Q (t Q)) M ≤ cycleWeight (cut Q u) M:=by
      by_cases e:Q = Z₀
      · subst Q
        simp only [t,if_true]
        exact ⟨hz,hz',fun u hu hu' => ez.le.trans (Nat.find_min' ne ⟨u,hu,hu',rfl⟩)⟩
      · rw [show t Q = y from if_neg e]
        exact ⟨hy,h Q ((mem_insert.mp hq).resolve_left e)⟩
    have trial (Q) (hq:Q ∈ insert Z₀ T): ∀ᶠ a:k in cofinite,
        pencil y z a ∉ Q ∧ cycleWeight (cut Q (pencil y z a)) M ≤ cycleWeight (cut Q (t Q)) M:=by
      have hm:=wt_eq V (proper Q hq (t Q) (ht Q hq).1 (ht Q hq).2.1)
      have hv:t Q = y ∨ t Q = z:=by unfold t; split <;> simp
      have off: ∀ᶠ a:k in cofinite,pencil y z a ∉ Q:=by
        by_cases hs: ∃ b:k,pencil y z b ∈ Q
        · obtain ⟨b,hb⟩:=hs
          have he: ∀ᶠ a:k in cofinite,a ≠ b:= (Set.finite_singleton b).compl_mem_cofinite
          filter_upwards [he] with a ha
          intro ha'
          have hh:=both_in (t:=1) (A:=Q) (y:=y) (z:=z) ha
            (by simpa using ha') (by simpa using hb)
          simp only [one_mul] at hh
          exact (ht Q hq).2.1 (hv.elim (fun e => e.symm ▸ hh.1) (fun e => e.symm ▸ hh.2))
        · exact Eventually.of_forall (not_exists.mp hs)
      filter_upwards [off,generic_length (k:=k) M (ht Q hq).1 hv hm.symm] with a ha hc
      refine ⟨ha,ENat.natCast_le_natCast.mp ?_⟩
      rw [wt_eq V (proper Q hq (pencil y z a) (M.add_mem hy (M.mul_mem_left _ hz)) ha)]
      exact hc
    have good: ∀ᶠ a:k in cofinite,∀ Q: ↥(insert Z₀ T),
        pencil y z a ∉ Q.val ∧ cycleWeight (cut Q.val (pencil y z a)) M ≤
          cycleWeight (cut Q.val (t Q.val)) M:=
      eventually_all.mpr (fun Q => trial Q.val Q.property)
    obtain ⟨a,ha⟩:=good.exists
    exact ⟨pencil y z a,M.add_mem hy (M.mul_mem_left _ hz),fun Q hq =>
      ⟨(ha ⟨Q,hq⟩).1,fun u hu hu' => (ha ⟨Q,hq⟩).2.trans ((ht Q hq).2.2 u hu hu')⟩⟩

end
end Koala6979.Solve15
