import ProximityPrize.SubmissionLower.Rank80

/-! Splitting seed-contact order across the factors of a jet. On a
non-dominant surface the generic fibre ideal is prime and principal.
The cut-off order is below the characteristic. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace Rank87
noncomputable section
open Polynomial Finset
open K1_14 (Jet Shape seedHasse)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active dual orderOn RowCaps sectionDegree)
open K1_14_2_2_3 (shiftedWord)
open K1_14_2_6_2 (seedIndex seed_iter coordDeriv)
open K1_14_2_4_2 (factorial_ne_zero)
open K1_14_2_2_4 (pairCap)
open Lower6960 DifferentialContact
open P1_7_4_1
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3_2
open scoped nonZeroDivisors Classical
set_option backward.isDefEq.respectTransparency false

open Rank80

private theorem pieces {R : Type*} [CommRing R] [IsDomain R]
    {J : Ideal R} (pj : J.IsPrime) {g : R} (hg : J = Ideal.span {g}) (gn : g ≠ 0)
    (n : ℕ) {x y : R} (h : g^n ∣ x*y) :
    ∃ a b : ℕ, a+b=n ∧ g^a ∣ x ∧ g^b ∣ y := by
  induction n generalizing x y with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ n ih =>
    have hmem : x*y ∈ J := by
      rw [hg,Ideal.mem_span_singleton]
      exact (dvd_pow_self g (Nat.succ_ne_zero n)).trans h
    rcases pj.mem_or_mem hmem with hx | hy
    · rw [hg,Ideal.mem_span_singleton] at hx
      obtain ⟨z,rfl⟩:=hx
      rw [pow_succ',mul_assoc] at h
      obtain ⟨a,b,eq,hx,hy⟩:=ih ((mul_dvd_mul_iff_left gn).mp h)
      exact ⟨a+1,b,by omega,by rw [pow_succ']; exact mul_dvd_mul_left g hx,hy⟩
    · rw [hg,Ideal.mem_span_singleton] at hy
      obtain ⟨z,rfl⟩:=hy
      rw [pow_succ',mul_left_comm] at h
      obtain ⟨a,b,eq,hx,hy⟩:=ih ((mul_dvd_mul_iff_left gn).mp h)
      exact ⟨a,b+1,by omega,hx,by rw [pow_succ']; exact mul_dvd_mul_left g hy⟩

private theorem word_div {F : Type*} [Field F] {f g : MvPolynomial (Fin 2) F}
    {n:ℕ} (h : g^n ∣ f) (w:List (Fin 2)) (hw:w.length<n) :
    g^(n-w.length) ∣ partialWord f w := by
  induction w with
  | nil => simpa [partialWord] using h
  | cons i w ih =>
    rw [List.length_cons] at hw ⊢
    obtain ⟨x,hx⟩:=ih (by omega)
    rw [partialWord,hx,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow]
    apply dvd_add
    · rw [show n-(w.length+1)=n-w.length-1 by omega]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hi : g^(n-(w.length+1)) ∣ g^(n-w.length) :=
      pow_dvd_pow _ (show n-(w.length+1) ≤ n-w.length by omega)
    exact dvd_mul_of_dvd_left hi _

/-- On a nondual fibre the argument applies for every order whose preceding
derivative order is below the characteristic. -/
theorem distribute_le {I : Ideal Ambient} (act:Active I) (dualI:¬dual I)
    {P Q:Jet} {s:Shape} (cap:RowCaps (P*Q) s) (small:s.U<K1.p)
    {n:ℕ} (le:n ≤ K1.p) (nat:Native I n (P*Q)) :
    ∃ a b:ℕ, a+b=n ∧ Native I a P ∧ Native I b Q:=by
  cases n with
  | zero => exact ⟨0,0,rfl,fun _ h => by omega,fun _ h => by omega⟩
  | succ r =>
    have rs:r<K1.p:=Nat.lt_of_succ_le le
    letI : I.IsPrime := act.prime
    letI : (I.comap jetInclude).IsPrime := Ideal.comap_isPrime jetInclude I
    let F := imageFibreMap I
    let J := I.map F
    haveI : CharP FX K1.p := charP_of_injective_ringHom seedEmbedding.injective K1.p
    haveI : CharP (JetImageField I) K1.p := charP_of_injective_ringHom
      (((jetImageMap I).comp (MvPolynomial.C (R:=FX))).injective) K1.p
    have test : fibreContact J (F (toJet (P*Q))) r := by
      intro w hw
      change partialWord (specializeJets (jetImageMap I) (toJet (P*Q))) w ∈ J
      rw [←specialize_shiftedWord]
      exact Ideal.mem_map_of_mem F (nat w (by omega))
    have high : F (toJet (P*Q)) ∈ J ^ (r+1) := by
      by_cases z : F (toJet (P*Q)) = 0
      · rw [z];exact Ideal.zero_mem _
      have mem : F (toJet (P*Q)) ∈ J := test [] (by simp)
      obtain ⟨g,hg⟩ := fibre_principal I act dualI (fun he => z (Ideal.mem_bot.mp (show F (toJet (P*Q)) ∈ (⊥ : Ideal (GenericFibre I)) from (show J = ⊥ from he) ▸ mem)))
      change J = Ideal.span {g} at hg
      obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (show F (toJet (P*Q)) ∈ Ideal.span {g} by rwa [←hg])
      have gn : g ≠ 0 := fun hz => z (by rw [hq,hz,zero_mul])
      have qn : q ≠ 0 := fun hz => z (by rw [hq,hz,mul_zero])
      have lt : (F (toJet (P*Q))).totalDegree < K1.p := (proj_deg (jetImageMap I) cap).trans_lt small
      rw [hq,MvPolynomial.totalDegree_mul_of_isDomain gn qn] at lt
      exact fibre_power (fibre_prime I) hg gn (by omega) rs test
  
    obtain ⟨g,hg⟩ : ∃ g:GenericFibre I,J=Ideal.span {g}:=by
      by_cases hz:J=⊥
      · exact ⟨0,by simp [hz]⟩
      exact fibre_principal I act dualI hz
    have native {R:Jet} {a:ℕ} (d:g^a ∣ F (toJet R)) : Native I a R:=by
      intro w hw
      rw [←fibre_comap I]
      change specializeJets (jetImageMap I) (toJet (shiftedWord R w)) ∈ J
      rw [specialize_shiftedWord,hg,Ideal.mem_span_singleton]
      exact (dvd_pow_self _ (by omega:a-w.length≠0)).trans (word_div d w hw)
    rw [hg,Ideal.span_singleton_pow,Ideal.mem_span_singleton,map_mul,map_mul] at high
    by_cases zero:g=0
    · rw [zero,zero_pow (by omega:r+1≠0),zero_dvd_iff,mul_eq_zero] at high
      rcases high with h | h
      · exact ⟨r+1,0,by omega,native (h.symm ▸ dvd_zero _),fun _ h => by omega⟩
      exact ⟨0,r+1,by omega,fun _ h => by omega,native (h.symm ▸ dvd_zero _)⟩
    obtain ⟨a,b,h,hp,hq⟩:=pieces (fibre_prime I) hg zero (r+1) high
    exact ⟨a,b,h,native hp,native hq⟩

theorem distribute {I : Ideal Ambient} (act:Active I) (dualI:¬dual I)
    {P Q:Jet} {s:Shape} (cap:RowCaps (P*Q) s) (small:s.U<K1.p)
    {n:ℕ} (le:n ≤ 10) (nat:Native I n (P*Q)) :
    ∃ a b:ℕ, a+b=n ∧ Native I a P ∧ Native I b Q :=
  distribute_le act dualI cap small (le.trans (by decide)) nat

end
end Rank87

