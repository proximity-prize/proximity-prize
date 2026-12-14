import ProximityPrize.SubmissionLower.RegularPair68
set_option Elab.async false
set_option autoImplicit true
section
namespace Generators67
open Ideal IsLocalRing RingTheory.Sequence
open scoped Pointwise
universe u v
section Local
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
private theorem regular_add_mem {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (a : R) (J : Ideal R) (hJ : J ≤ maximalIdeal R)
    (h : ∀ P ∈ associatedPrimes R M, a ∈ P → ¬ J ≤ P) :
    ∃ b ∈ J, IsSMulRegular M (a + b) := by
  classical
  let A := {P ∈ associatedPrimes R M | a ∈ P}
  have hA : A.Finite := (associatedPrimes.finite R M).subset fun _ hP => hP.1
  have hav : ¬ ((J : Set R) ⊆ ⋃ P ∈ A, (P : Set R)) := by
    intro hall
    obtain ⟨P, hP, hJP⟩ :=
      (J.subset_union_prime_finite hA (f := id) ⊥ ⊥
        (fun P hP _ _ => (show IsAssociatedPrime P M from hP.1).isPrime)).mp hall
    exact h P hP.1 hP.2 hJP
  obtain ⟨b, hb, hbA⟩ := Set.not_subset.mp hav
  let bad (P : Ideal R) := {n : ℕ | a + b ^ (n + 1) ∈ P}
  have hbad (P : Ideal R) (hP : P ∈ associatedPrimes R M) : (bad P).Finite := by
    have hp : P.IsPrime := (show IsAssociatedPrime P M from hP).isPrime
    have hlt (i j : ℕ) (hi : i ∈ bad P) (hj : j ∈ bad P) (hij : i < j) : False := by
      have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
      have he : j + 1 = (i + 1) + (j - i) := by omega
      have hd : b ^ (i + 1) * (1 - b ^ (j - i)) ∈ P := by
        rw [mul_sub, mul_one, ← pow_add, ← he]
        simpa only [add_sub_add_left_eq_sub] using P.sub_mem hi hj
      have hu : IsUnit (1 - b ^ (j - i)) :=
        isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).pow_mem_of_mem (hJ hb) _ hpos)
      have hbP : b ∈ P := hp.mem_of_pow_mem _
        ((hp.mem_or_mem hd).resolve_right fun hm => hp.ne_top (P.eq_top_of_isUnit_mem hm hu))
      have haP : a ∈ P := by
        simpa only [add_sub_cancel_right] using
          P.sub_mem hi (P.pow_mem_of_mem hbP (i + 1) (Nat.succ_pos i))
      exact hbA (Set.mem_iUnion₂.mpr ⟨P, ⟨hP, haP⟩, hbP⟩)
    apply Set.Subsingleton.finite
    intro i hi j hj
    exact (lt_trichotomy i j).elim (fun h => (hlt i j hi hj h).elim)
      (fun h => h.elim id (fun h => (hlt j i hj hi h).elim))
  obtain ⟨n, hn⟩ := ((associatedPrimes.finite R M).biUnion hbad).exists_notMem
  refine ⟨b ^ (n + 1), J.pow_mem_of_mem hb _ (by omega), ?_⟩
  by_contra hreg
  have hh : a + b ^ (n + 1) ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
    rwa [biUnion_associatedPrimes_eq_compl_regular R M]
  obtain ⟨P, hP, hhP⟩ := Set.mem_iUnion₂.mp hh
  exact hn (Set.mem_iUnion₂.mpr ⟨P, hP, hhP⟩)

private theorem changeHead {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {a b : R} {rs : List R} (hm : ∀ t ∈ a :: rs, t ∈ maximalIdeal R)
    (hb : b ∈ Ideal.ofList rs) (reg : IsWeaklyRegular M (a :: rs)) :
    IsWeaklyRegular M ((a+b) :: rs) := by
  let J := Ideal.ofList rs
  have hJm : J ≤ maximalIdeal R := Ideal.span_le.mpr
    (fun z hz => hm z (List.mem_cons_of_mem _ hz))
  have happ := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal reg
    (show List.Perm (a :: rs) (rs ++ [a]) from List.perm_append_comm (l₁ := [a])) hm
  obtain ⟨hrs, hlast⟩ := (isWeaklyRegular_append_iff M rs [a]).mp happ
  let T : Submodule R M := J • ⊤
  have ha : IsSMulRegular (M ⧸ T) a := (isWeaklyRegular_singleton_iff _ _).mp hlast
  have hnew : IsSMulRegular (M ⧸ T) (a+b) := by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at ha ⊢
    intro x hx
    apply ha
    have hbT : b • x ∈ T := by
      apply (Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem J).mpr hb) :
        Ideal.span {b} • (⊤ : Submodule R M) ≤ T)
      rw [Submodule.ideal_span_singleton_smul]
      exact Submodule.smul_mem_pointwise_smul x b ⊤ trivial
    rw [add_smul] at hx
    simpa only [add_sub_cancel_right] using T.sub_mem hx hbT
  have hr := (isWeaklyRegular_append_iff M rs [a+b]).mpr
    ⟨hrs,(isWeaklyRegular_singleton_iff _ _).mpr hnew⟩
  have perm : List.Perm ((a+b)::rs) (rs ++ [a+b]) :=
    show List.Perm ([a+b] ++ rs) (rs ++ [a+b]) from List.perm_append_comm
  apply IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hr perm.symm
  intro z hz
  rcases List.mem_cons.mp (perm.mem_iff.mpr hz) with rfl | hz
  · exact Ideal.add_mem _ (hm a List.mem_cons_self) (hJm hb)
  · exact hm z (List.mem_cons_of_mem _ hz)

private def HasSeq (R M : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) (n : ℕ) : Prop :=
  ∃ rs : List R, rs.length = n ∧ (∀ t ∈ rs, t ∈ I) ∧ IsWeaklyRegular M rs

variable (I : Ideal R) (hproper : I ≤ maximalIdeal R)
include hproper
private theorem dropSeq (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (xm : x ∈ I) (hx : IsSMulRegular M x)
    (ref : HasSeq R M I (n+1)) : HasSeq R (QuotSMulTop x M) I n := by
  induction n generalizing M with
  | zero => exact ⟨[],rfl,by simp,IsWeaklyRegular.nil _ _⟩
  | succ n ih =>
    obtain ⟨l,len,mem,reg⟩ := ref
    match l with
    | [] => simp at len
    | [a] => simp at len
    | a :: c :: rs =>
      let J := Ideal.ofList (c::rs)
      have jmem : J ≤ I :=
        Ideal.span_le.mpr (fun z hz => mem z (List.mem_cons_of_mem _ hz))
      obtain ⟨ha,hcs⟩ := (isWeaklyRegular_cons_iff M _ _).mp reg
      have hc := ((isWeaklyRegular_cons_iff _ _ _).mp hcs).1
      obtain ⟨b,hb,hbreg⟩ := regular_add_mem (M:=QuotSMulTop x M) a J (jmem.trans hproper) (by
        intro P hP ap jp
        exact K1_13_7_5_3_3_1.pair_not_associated ha hc hx hP ap (jp (Ideal.subset_span List.mem_cons_self)))
      have ym := Ideal.add_mem _ (mem a List.mem_cons_self) (jmem hb)
      have hch := changeHead (fun z hz => hproper (mem z hz)) hb reg
      obtain ⟨hy,ht⟩ := (isWeaklyRegular_cons_iff M _ _).mp hch
      have hxy : IsWeaklyRegular M [x,a+b] :=
        IsWeaklyRegular.cons hx ((isWeaklyRegular_singleton_iff _ _).mpr hbreg)
      have hyx : IsWeaklyRegular M [a+b,x] :=
        IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hxy
          (List.Perm.swap _ _ []) (by simp only [List.forall_mem_cons]; exact ⟨hproper xm,hproper ym,by simp⟩)
      have hx' := (isWeaklyRegular_singleton_iff _ _).mp
        ((isWeaklyRegular_cons_iff _ _ _).mp hyx).2
      obtain ⟨tail,hlen,hm,hreg⟩ := ih (QuotSMulTop (a+b) M) hx'
        ⟨c::rs,Nat.succ.inj len,fun z hz => mem z (List.mem_cons_of_mem _ hz),ht⟩
      have seq : IsWeaklyRegular M ((a+b)::x::tail) :=
        IsWeaklyRegular.cons hy (IsWeaklyRegular.cons hx' hreg)
      have sw : IsWeaklyRegular M (x::(a+b)::tail) :=
        IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal seq
          (List.Perm.swap _ _ _) (by simp only [List.forall_mem_cons]; exact ⟨hproper ym,hproper xm,fun z hz => hproper (hm z hz)⟩)
      exact ⟨(a+b)::tail,by simp [hlen],by simp only [List.forall_mem_cons]; exact ⟨ym,hm⟩,
        ((isWeaklyRegular_cons_iff M _ _).mp sw).2⟩

private theorem weaklyRegular_of_seq (rs : List R) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hm : ∀ a ∈ rs, a ∈ I)
    (hI : I ≤ (Ideal.ofList rs ⊔ Module.annihilator R M).radical)
    (href : HasSeq R M I rs.length) :
    IsWeaklyRegular M rs := by
  induction rs generalizing M with
  | nil => exact IsWeaklyRegular.nil R M
  | cons a rs ih =>

    obtain ⟨r, hrm, hreg⟩ : ∃ r ∈ I, IsSMulRegular M r := by
      obtain ⟨l,len,mem,reg⟩ := href
      cases l with
      | nil => simp at len
      | cons r t => exact ⟨r,mem r List.mem_cons_self,((isWeaklyRegular_cons_iff M _ _).mp reg).1⟩
    let J := Ideal.ofList rs
    have hJm : J ≤ I := Ideal.span_le.mpr
      (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    obtain ⟨b, hb, hab⟩ := regular_add_mem (M := M) a J (hJm.trans hproper) (by
      intro P hP haP hJP
      have hassoc : IsAssociatedPrime P M := hP
      have hprime := hassoc.isPrime
      have hle : Ideal.ofList (a :: rs) ⊔ Module.annihilator R M ≤ P := by
        rw [Ideal.ofList_cons]
        exact sup_le (sup_le ((Ideal.span_singleton_le_iff_mem P).mpr haP) hJP)
          (by simpa only [Submodule.annihilator_top] using hassoc.annihilator_le)
      have hrP := hprime.radical_le_iff.mpr hle (hI hrm)
      have hru : r ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) :=
        Set.mem_iUnion₂.mpr ⟨P, hP, hrP⟩
      rw [biUnion_associatedPrimes_eq_compl_regular R M] at hru
      exact hru hreg)
    let M' := QuotSMulTop (a + b) M
    have habann : a + b ∈ Module.annihilator R M' := QuotSMulTop.mem_annihilator M (a + b)
    have hann : Module.annihilator R M ≤ Module.annihilator R M' :=
      (Submodule.mkQ _).annihilator_le_of_surjective (Submodule.mkQ_surjective _)
    have hle : Ideal.ofList (a :: rs) ⊔ Module.annihilator R M ≤
        J ⊔ Module.annihilator R M' := by
      rw [Ideal.ofList_cons]
      refine sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_left)
        (hann.trans le_sup_right)
      have hsum : a + b ∈ J ⊔ Module.annihilator R M' := Ideal.mem_sup_right habann
      have hb' : b ∈ J ⊔ Module.annihilator R M' := Ideal.mem_sup_left hb
      simpa only [add_sub_cancel_right] using (J ⊔ Module.annihilator R M').sub_mem hsum hb'
    have htail := ih M' (fun z hz => hm z (List.mem_cons_of_mem _ hz))
      (hI.trans (Ideal.radical_mono hle)) (dropSeq I hproper rs.length M (Ideal.add_mem _ (hm a List.mem_cons_self) (hJm hb)) hab href)
    have hcons : IsWeaklyRegular M ((a + b) :: rs) := IsWeaklyRegular.cons hab htail

    have hm' : ∀ z ∈ (a+b)::rs, z ∈ I := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Ideal.add_mem _ (hm a List.mem_cons_self) (hJm hb)
      · exact hm z (List.mem_cons_of_mem _ hz)
    simpa only [add_neg_cancel_right] using changeHead (fun z hz => hproper (hm' z hz)) ((Ideal.ofList rs).neg_mem hb) hcons

omit hproper in
theorem generators (ref rs : List R) (hlen : ref.length = rs.length)
    (hI : Ideal.ofList rs ≤ maximalIdeal R)
    (hmem : ∀ a ∈ ref, a ∈ Ideal.ofList rs) (href : IsWeaklyRegular R ref) :
    IsWeaklyRegular R rs := by
  exact weaklyRegular_of_seq _ hI rs R (fun _ hz => Ideal.subset_span hz)
    (le_sup_left.trans Ideal.le_radical) ⟨ref,hlen,hmem,href⟩
end Local
end Generators67
end
