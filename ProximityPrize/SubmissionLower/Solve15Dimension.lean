import ProximityPrize.SubmissionLower.Solve15Pencil

section MergedSolve15Order

/-! Local order of a section and the simultaneous minimum on its components. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve15
noncomputable section
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step cycleLength_pos
  cycleLength_eq_zero_of_not_le cycleLength_self exists_prime_colon principalCut_cycleLength_ge)
open Finset
open scoped Classical

variable {k R:Type*} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
variable {P J U M:Ideal R} [M.IsPrime] {x y:R} {r:ℕ}

private theorem stabilize (A:Ideal R) (x:R) :
    ∃ d:ℕ,∀ n:ℕ,∀ t,x^(n+d)*t ∈ A → x^d*t ∈ A:=by
  let C:ℕ →o Submodule R R:=
    ⟨fun i => A.colon {x^i},by
      intro i j hij t ht
      simp only [Submodule.mem_colon_singleton,smul_eq_mul] at ht ⊢
      rw [show j = j-i+i by omega,pow_add]
      simpa only [mul_comm t,mul_assoc] using A.mul_mem_left (x^(j-i))
        (by simpa only [mul_comm t] using ht:x^i*t ∈ A)⟩
  obtain ⟨d,hd⟩:=monotone_stabilizes_iff_noetherian.mpr (inferInstance:IsNoetherian R R) C
  refine ⟨d,fun n t ht => ?_⟩
  have he:C (n+d) ≤ C d:= (hd (n+d) (Nat.le_add_left _ _)).ge
  have hh:t ∈ C (n+d):=Submodule.mem_colon_singleton.mpr (by
    rw [smul_eq_mul,mul_comm]; exact ht)
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp (he hh)

private theorem change_power (hp:P.IsPrime) (hy:y ∉ P) (x:R) :
    ∃ d:ℕ,∀ n l:ℕ,
    (cut (cut P (y^(l+1))) (x^(n+d))).colon {y} ≤ cut (cut P (y^l)) (x^n):=by
  obtain ⟨d,hd⟩:=stabilize (cut P y) x
  refine ⟨d,?_⟩
  intro n l t ht
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm t] at ht
  obtain ⟨u,hu,v,hv,e⟩:=Submodule.mem_sup.mp ht
  obtain ⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hv
  have drop:cut P (y^(l+1)) ≤ cut P y:=by
    rw [← pow_drop P y l]
    exact le_sup_left
  have hq:x^d*q ∈ cut P y:=by
    apply hd n
    rw [← add_sub_cancel_left u (x^(n+d)*q),e]
    exact (cut P y).sub_mem ((cut P y).mul_mem_right t (here _ _)) (drop hu)
  obtain ⟨a,ha,b,hb,eq⟩:=Submodule.mem_sup.mp hq
  obtain ⟨z,rfl⟩:=Ideal.mem_span_singleton.mp hb
  have hz:t-x^n*z ∈ cut P (y^l):=by
    rw [cut,← (Part23.RegularMod.of_prime hp hy).pow_colon l,
      Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]
    rw [show y*(t-x^n*z) = u+x^n*a by
      rw [mul_sub,← e,pow_add,mul_assoc (x^n),← eq]; ring]
    exact Ideal.add_mem _ hu (Ideal.mem_sup_left (P.mul_mem_left _ ha))
  exact Submodule.mem_sup.mpr ⟨_,hz,_,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,sub_add_cancel _ _⟩

private theorem order_one (hu:U.IsPrime) (hx:x ∉ U) (hm: (cut U x).IsMinimalPrime M)
    (ord:x ∈ M^r ⊔ U): (r:ℕ∞) ≤ cycleLength (cut U x) M:=by
  letI:=hu
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp ord
  have e:cut U (a+b) = cut U a:=by
    apply le_antisymm
    · exact cut_le.mpr ⟨le_sup_left,Ideal.add_mem _ (here _ _) (Ideal.mem_sup_left hb)⟩
    · refine cut_le.mpr ⟨le_sup_left,?_⟩
      simpa only [add_sub_cancel_right] using
        (cut U (a+b)).sub_mem (here _ _) (Ideal.mem_sup_left hb)
  rw [e] at hm ⊢
  refine principalCut_cycleLength_ge (fun h => hx (U.add_mem h hb)) hm ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I:=M),← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

private theorem order_many (hu:U.IsPrime) (hx:x ∉ U) (hm: (cut U x).IsMinimalPrime M)
    (ord:x ∈ M^r ⊔ U) (n:ℕ) :
    (↑(n*r):ℕ∞) ≤ cycleLength (cut U (x^n)) M:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cycleLength_step _ M x,(Part23.RegularMod.of_prime hu hx).pow_colon,
      show _ ⊔ Ideal.span {x} = _ from pow_drop U x n,Nat.succ_mul,Nat.cast_add]
    exact add_le_add ih (order_one hu hx hm ord)

/-- An auxiliary curve through the mark gives a lower bound for the whole
two-equation length. No Cohen-Macaulay hypothesis on the surface is used.
For each fixed n the error d in the exponent of x is independent of N. -/
theorem local_lower (hp:P.IsPrime) (hy:y ∉ P) (hu:U.IsPrime)
    (hle:cut P y ≤ U) (hx:x ∉ U) (hm: (cut U x).IsMinimalPrime M)
    (ord:x ∈ M^r ⊔ P) (n:ℕ) :
    (↑(n*r):ℕ∞) ≤ cycleLength (cut (cut P x) (y^n)) M:=by
  have ho:x ∈ M^r ⊔ U:= (sup_le_sup le_rfl (le_sup_left.trans hle)) ord
  have growth (l:ℕ): ∃ c:ℕ,∀ N:ℕ,
      (↑(N*(l*r)):ℕ∞) ≤ cycleLength (cut (cut P (y^l)) (x^(N+c))) M:=by
    induction l with
    | zero => exact ⟨0,fun _ => by simp⟩
    | succ l ih =>
      obtain ⟨d,hd⟩:=change_power hp hy x
      obtain ⟨c,hc⟩:=ih
      refine ⟨c+d,fun N => ?_⟩
      have inc:cut (cut (cut P (y^(l+1))) (x^(N+c+d))) y ≤ cut U (x^N):=by
        rw [show cut (cut (cut P (y^(l+1))) (x^(N+c+d))) y =
              cut (cut (cut P (y^(l+1))) y) (x^(N+c+d)) from sup_right_comm _ _ _,
            pow_drop]
        exact sup_le_sup hle (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow _ (by omega)))
      rw [← Nat.add_assoc,cycleLength_step _ M y,Nat.succ_mul l,Nat.mul_add,Nat.cast_add]
      exact add_le_add ((hc N).trans (len_anti M (hd (N+c) l)))
        ((order_many hu hx hm ho N).trans (len_anti M inc))
  obtain ⟨c,hc⟩:=growth n
  let L:=cycleLength (cut (cut P x) (y^n)) M
  change (↑(n*r):ℕ∞) ≤ L
  by_cases ht:L = ⊤
  · rw [ht]; exact le_top
  have ee: (L.toNat:ℕ∞) = L:=ENat.natCast_toNat ht
  have bound (N:ℕ):N*(n*r) ≤ (N+c)*L.toNat:=by
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_mul (N+c),ee]
    have eq:cut (cut P x) (y^n) = cut (cut P (y^n)) x:=sup_right_comm _ _ _
    unfold L
    rw [eq]
    exact (hc N).trans (len_power M _ x (N+c))
  rw [← ee]
  apply ENat.natCast_le_natCast.mpr
  by_contra! h
  let N:=c*L.toNat+1
  have e:= (Nat.mul_le_mul_left N (show L.toNat+1 ≤ n*r from h)).trans (bound N)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul N c] at e
  unfold N at e
  omega

def branches (J M:Ideal R):=
  J.minimalPrimesFinset.filter fun «Z» => «Z» ≤ M

theorem branch_mem {«Z» :Ideal R} :
    «Z» ∈ branches J M ↔ J.IsMinimalPrime «Z» ∧ «Z» ≤ M:=by
  rw [branches,mem_filter,Ideal.mem_minimalPrimesFinset]
  rfl

/-- The reverse estimate uses prime filtration on the first divisor.
Embedded primes at the mark cost at most one per filtration step,
independently of the exponent of the second equation. -/
theorem local_upper (V:Part23.Slices k R) (M:Ideal R) [M.IsPrime]
    (J:Ideal R) (y:R)
    (pure: ∀ A:Ideal R,A.IsPrime → J ≤ A → A < M → J.IsMinimalPrime A)
    (sect: ∀ «Z» ∈ branches J M,(cut «Z» y).IsMinimalPrime M) :
    ∃ c:ℕ,∀ n:ℕ,cycleLength (cut J (y^n)) M ≤
      (↑(c+n*(∑ «Z» ∈ branches J M,cycleWeight J «Z» * cycleWeight (cut «Z» y) M)):ℕ∞):=by
  let T:=branches J M
  let m («Z» :Ideal R):=cycleWeight (cut «Z» y) M
  let bill (D:Ideal R):= ∑ «Z» ∈ T,cycleWeight D «Z» * m «Z»
  have hT («Z» :Ideal R) (hz: «Z» ∈ T):J.IsMinimalPrime «Z» := (branch_mem.mp hz).1
  suffices aux: ∀ I:Ideal R,J ≤ I →
      ∃ c:ℕ,∀ n:ℕ,cycleLength (cut I (y^n)) M ≤ (↑(c+n*bill I):ℕ∞) from
    aux J le_rfl
  intro I
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h I ih =>
    intro hji
    by_cases ht:I = ⊤
    · subst I
      refine ⟨0,fun n => ?_⟩
      rw [cycleLength_eq_zero_of_not_le (show ¬ cut (⊤ :Ideal R) (y^n) ≤ M from
        fun h => (inferInstance:M.IsPrime).ne_top (top_unique (le_sup_left.trans h)))]
      exact bot_le
    obtain ⟨g,hg,hp⟩:=exists_prime_colon I ht
    let A:=I.colon {g}
    let B:=cut I g
    have hia:I ≤ A:=Ideal.le_colon
    have hib:I < B:=lt_of_le_not_ge le_sup_left (fun h => hg (h (here _ _)))
    obtain ⟨c,hc⟩:=ih B hib (hji.trans hib.le)
    have fin («Z») (h:J.IsMinimalPrime «Z») :
        @cycleLength R _ B «Z» h.isPrime ≠ ⊤ :=by
      letI:=h.isPrime
      have hfin:= (Part23.prime_filtration V J ∅ (by simp)).1 «Z» h
      exact ((len_anti «Z» (hji.trans hib.le)).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    have wt («Z») (hz: «Z» ∈ T):cycleWeight I «Z» =
        cycleWeight B «Z» + (if «Z» = A then 1 else 0):=by
      have h:=hT «Z» hz
      letI:=h.isPrime
      have term:cycleLength A «Z» = if «Z» = A then 1 else 0:=by
        split_ifs with e
        · subst «Z»; exact cycleLength_self A
        · exact cycleLength_eq_zero_of_not_le
            (fun h' => e (le_antisymm (h.2 ⟨hp,hji.trans hia⟩ h') h'))
      have hf:cycleLength A «Z» ≠ ⊤ :=by rw [term]; split <;> simp
      simp only [cycleWeight,dite_eq_left h.isPrime]
      rw [cycleLength_step I «Z» g,ENat.toNat_add hf (fin «Z» h)]
      change (cycleLength A «Z»).toNat + (cycleLength B «Z»).toNat = _
      rw [term]
      split_ifs <;> simp [add_comm]
    have cost:bill I = bill B + (if A ∈ T then m A else 0):=by
      unfold bill
      rw [← Finset.sum_ite_eq' T A m,← sum_add_distrib]
      refine sum_congr rfl (fun «Z» hz => ?_)
      rw [wt «Z» hz,add_mul,ite_mul,one_mul,zero_mul]
    refine ⟨c+1,fun n => ?_⟩
    have htA:cycleLength (cut A (y^n)) M ≤ (↑(1+n*(if A ∈ T then m A else 0)):ℕ∞):=by
      by_cases ha:A ∈ T
      · rw [if_pos ha,Nat.cast_add,Nat.cast_mul,
          show (↑(m A):ℕ∞) = cycleLength (cut A y) M from wt_eq V (sect A ha)]
        exact (len_power M A y n).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
      rw [if_neg ha,mul_zero,add_zero,Nat.cast_one]
      by_cases he:A ≤ M
      · have eq:A = M:=by
          by_contra hne
          exact ha (branch_mem.mpr ⟨pure _ hp (hji.trans hia) (lt_of_le_of_ne he hne),he⟩)
        exact (len_anti M (show M ≤ cut A (y^n) by rw [← eq]; exact le_sup_left)).trans_eq
          (cycleLength_self M)
      rw [cycleLength_eq_zero_of_not_le (show ¬ cut A (y^n) ≤ M from
        fun h => he (le_sup_left.trans h))]
      exact zero_le_one
    have colon:cut A (y^n) ≤ (cut I (y^n)).colon {g}:=by
      apply cut_le.mpr
      constructor
      · intro t ht
        exact Submodule.mem_colon_singleton.mpr (Ideal.mem_sup_left
          (Submodule.mem_colon_singleton.mp ht))
      · exact Ideal.le_colon (here _ _)
    have eq:cut (cut I (y^n)) g = cut B (y^n):=sup_right_comm _ _ _
    rw [cycleLength_step _ M g,show _ ⊔ Ideal.span {g} = _ from eq,cost]
    refine (add_le_add ((len_anti M colon).trans htA) (hc n)).trans_eq ?_
    rw [← Nat.cast_add]
    congr 1
    ring

end
end Koala6979.Solve15

end MergedSolve15Order

section MergedSolve15Dimension

/-! Order allocation on a native surface. Dimension is the degree of
the affine Hilbert polynomial, as in Proof06.Pair.dim. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve15
noncomputable section
open MvPolynomial Finset
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight)
open scoped Classical

variable {k:Type*} [Field k] {d:ℕ}
  {P U C M:Ideal (Part23.Jets k d)} {x y:Part23.Jets k d}

abbrev dim (P:Ideal (Part23.Jets k d)):= (affineHilbertPolynomial P).natDegree

theorem dim_drop (hp:P.IsPrime) (hu:U.IsPrime) (lt:P < U) :
    dim U < dim P:=by
  letI:=hp
  letI:=hu
  obtain ⟨z,hz,hz'⟩:=SetLike.exists_of_lt lt
  obtain ⟨Q,hq,hqu⟩:=Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨lt.le,hz⟩)
  have l:=principalCut_natDegree_affineHilbertPolynomial_add_one hz' hq
  have h:=natDegree_affineHilbertPolynomial_le_of_le hqu
  unfold dim
  omega

theorem dim_closed (M:Ideal (Part23.Jets k d)) (hm:M.IsMaximal):dim M = 0:=by
  letI:=hm
  letI:Field (Part23.Jets k d ⧸ M):=Ideal.Quotient.field M
  apply natDegree_affineHilbertPolynomial_eq_zero_iff.mpr
  exact finite_of_finite_type_of_isJacobsonRing k (Part23.Jets k d ⧸ M)

theorem closed_cut (hc:C.IsPrime) (hd:dim C = 1) (hm:M.IsPrime)
    (h:C ≤ M) (hy:y ∉ C) (hy' :y ∈ M) :
    (cut C y).IsMinimalPrime M:=by
  refine ⟨⟨hm,cut_le.mpr ⟨h,hy'⟩⟩,?_⟩
  intro Q hq hqm
  by_contra bad
  have lo:=dim_drop hq.1 hm (lt_of_le_not_ge hqm bad)
  have hi:=dim_drop hc hq.1 (lt_of_le_not_ge (le_sup_left.trans hq.2)
    (fun e => hy (e (hq.2 (here _ _)))))
  omega

theorem curve_dim (hp:P.IsPrime) (hd:dim P = 2) (hx:x ∉ P)
    (hc: (cut P x).IsMinimalPrime C):dim C = 1:=by
  letI:=hp
  have hh:=principalCut_natDegree_affineHilbertPolynomial_add_one hx hc
  unfold dim at hd ⊢
  omega

theorem branch_pure (hp:P.IsPrime) (hd:dim P = 2) (hx:x ∉ P)
    (hm:M.IsPrime) (hc:C.IsPrime) (h:cut P x ≤ C) (lt:C < M) :
    (cut P x).IsMinimalPrime C:=by
  letI:=hc
  obtain ⟨Q,hq,hqc⟩:=Ideal.exists_minimalPrimes_le h
  have e:Q = C:=by
    by_contra ne
    have hq' :=curve_dim hp hd hx hq
    have h₁:=dim_drop hq.isPrime hc (lt_of_le_of_ne hqc ne)
    have h₂:=dim_drop hc hm lt
    omega
  exact e ▸ hq

/-- Distribute an actual ambient order modulo P to local orders on its
minimal curves. Off-mark components receive zero. The bound on each
allocated order works for every proper last section through M. -/
theorem allocate [Infinite k] (V:Part23.Slices k (Part23.Jets k d))
    (hp:P.IsPrime) (hd:dim P = 2) (hx:x ∉ P) {r:ℕ} (hr:0 < r)
    (hm:M.IsMaximal) (hpm:P ≤ M) (ord:x ∈ M^r ⊔ P) :
    ∃ n:Ideal (Part23.Jets k d) → ℕ,
      r ≤ ∑ C ∈ (cut P x).minimalPrimesFinset,cycleWeight (cut P x) C * n C ∧
      ∀ C ∈ (cut P x).minimalPrimesFinset,0 < n C → C < M ∧ C ≤ M ∧
        ∀ y:Part23.Jets k d,y ∉ C → y ∈ M →
          (cut C y).IsMinimalPrime M ∧ n C ≤ cycleWeight (cut C y) M:=by
  letI:=hm.isPrime
  let J:=cut P x
  let T:=branches J M
  have ht (C) (hc:C ∈ T):J.IsMinimalPrime C ∧ C ≤ M:=branch_mem.mp hc
  have hlt (C) (hc:C ∈ T):C < M:=by
    have one:=curve_dim hp hd hx (ht C hc).1
    refine lt_of_le_of_ne (ht C hc).2 ?_
    intro e
    rw [e,dim_closed M hm] at one
    omega
  have proper (C) (hc:C ∈ T) (t) (h:t ∈ M) (h' :t ∉ C) :
      (cut C t).IsMinimalPrime M:=
    closed_cut (ht C hc).1.isPrime (curve_dim hp hd hx (ht C hc).1)
      hm.isPrime (ht C hc).2 h' h
  obtain ⟨y,hy,choose⟩:=common_minimum V M T hlt proper
  have xm:x ∈ M:= (sup_le (Ideal.pow_le_self hr.ne') hpm) ord
  have jm:J ≤ M:=cut_le.mpr ⟨hpm,xm⟩
  have ny:y ∉ P:=by
    obtain ⟨C,hc,hcm⟩:=Ideal.exists_minimalPrimes_le jm
    exact fun h => (choose C (branch_mem.mpr ⟨hc,hcm⟩)).1 (hc.le (Ideal.mem_sup_left h))
  obtain ⟨U,hu,hum⟩:=Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hpm,hy⟩)
  have du:=curve_dim hp hd ny hu
  have ul:U < M:=lt_of_le_of_ne hum (by
    intro e
    rw [e,dim_closed M hm] at du
    omega)
  have nu:x ∉ U:=by
    intro h
    have ju:J ≤ U:=cut_le.mpr ⟨le_sup_left.trans hu.le,h⟩
    have mem:U ∈ T:=branch_mem.mpr
      ⟨branch_pure hp hd hx hm.isPrime hu.isPrime ju ul,hum⟩
    exact (choose U mem).1 (hu.le (here _ _))
  have last:=closed_cut hu.isPrime du hm.isPrime hum nu xm
  obtain ⟨c,up⟩:=local_upper V M J y
    (fun _ ha h l => branch_pure hp hd hx hm.isPrime ha h l)
    (fun C hc => proper C hc y hy (choose C hc).1)
  let m (C):=cycleWeight (cut C y) M
  let bill:= ∑ C ∈ T,cycleWeight J C * m C
  have lo:r ≤ bill:=by
    have h: (c+1)*r ≤ c+(c+1)*bill:=
      ENat.natCast_le_natCast.mp
        ((local_lower hp ny hu.isPrime hu.le nu last ord (c+1)).trans (up (c+1)))
    by_contra! e
    have h' := (Nat.mul_le_mul_left (c+1) (show bill+1 ≤ r from e)).trans h
    rw [Nat.mul_add,mul_one] at h'
    omega
  refine ⟨fun C => if C ≤ M then m C else 0,?_,?_⟩
  · change r ≤ ∑ C ∈ J.minimalPrimesFinset,cycleWeight J C * (if C ≤ M then m C else 0)
    simpa only [bill,T,branches,sum_filter,mul_ite,mul_zero] using lo
  · intro C hc pos
    have l:C ≤ M:=by
      by_contra e
      simp only [if_neg e] at pos
      omega
    have mem:C ∈ T:=branch_mem.mpr ⟨Ideal.mem_minimalPrimesFinset.mp hc,l⟩
    simp only [if_pos l]
    exact ⟨hlt C mem,l,fun t hn ht' => ⟨proper C mem t ht' hn,(choose C mem).2 t ht' hn⟩⟩

end
end Koala6979.Solve15

end MergedSolve15Dimension
