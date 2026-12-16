import ProximityPrize.SubmissionLower.Layer89Jet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
set_option maxSynthPendingDepth 24
open K1
open K1_14 (L seedHasse)
open K1_14 (seedEmbedding)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2_1_1
open K1_14_2_2_2_1 (jetDegree_le seedDegree_le seedDegree_mul)
open Research6966 Research6966.RectangularHelperShift
open Research6966.HelperAvoidance (power)
open KoalaRect (rectEvaluated rectComplete)
variable {h W top x:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}

theorem shift_root (G P R : Jet) (U e:ℕ)
    (hG:Irreducible G) (hmove:UsesSeed G) (hP:P≠0) (hGP:G∣P) (hsmall:U<K1.p)
    (hcaps:∀j i,((P.coeff j).coeff i).totalDegree≤U)
    (hhasse:∀i r,r<e→G∣seedHasse i r R):G^e∣R:=by
  obtain ⟨i, hpos⟩ := exists_view_degree_pos G hmove
  have hbound : (view i G).natDegree < p :=
    ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hGP)
      ((view i).map_ne_zero_iff.mpr hP)).trans (view_degree_le i P U hcaps)).trans_lt hsmall
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  let : CharP OtherSeed p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
  have hirr : Irreducible (view i G) := (MulEquiv.irreducible_iff (view i)).mpr hG
  have hprime : Prime (view i G) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  apply (map_dvd_iff (view i)).mp
  rw [map_pow]
  apply dvd_pow_of_dvd_hasse hprime (derivative_not_dvd _ hpos hbound)
  intro r hr
  rw [← view_seedHasse]
  exact (map_dvd_iff (view i)).mpr (hhasse i r hr)

theorem forced_power {h N W U : ℕ} (hh : 0<h) (hw : W<N) {G P R : Jet}
    (irr : Irreducible G) (seeded : UsesSeed G)
    (np : P≠0) (div : G∣P) (small : U<K1.p)
    (caps : ∀ j i, ((P.coeff j).coeff i).totalDegree≤U)
    (shifts : ∀ (i : Fin 2) a, W+2*h*a≤N-1 → G∣K1_14.seedHasse i a R) :
    G^(1+(N-1-W)/(2*h))∣R := by
  apply shift_root G P R U _ irr seeded np div small caps
  intro i a ha
  apply shifts i a
  have le : a≤(N-1-W)/(2*h) := by omega
  have := (Nat.le_div_iff_mul_le (by omega : 0<2*h)).mp le
  rw [Nat.mul_comm a] at this
  omega


theorem power_prime {h W top:ℕ} (hp:0<h) (lt:W<top) {D:PoleData h} (Crt:CRTLift D)
    (word:K1.I→L) (s:Shape) (U:Fin 2→ℕ) {G:Jet} (irr:Irreducible G)
    (uses:K1_14_2.UsesSeed G) (small:s.U<K1.p)
    (common:∀ Q∈rectEvaluated Crt word s (top-1) U,G∣Q) :
    ∀ P∈rectComplete Crt word s W U,G^(1+(top-1-W)/(2*h))∣centerEval P := by
  intro P mem
  have row:centerEval P∈rectEvaluated Crt word s W U:=Submodule.subset_span ⟨P,mem,rfl⟩
  by_cases zero:centerEval P=0
  · rw [zero];exact dvd_zero _
  apply forced_power hp lt irr uses zero
    (common _ (mono Crt word s U (by omega) row)) small
  · intro j i
    by_cases z:((centerEval P).coeff j).coeff i=0
    · simp [z]
    · exact (K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U row) j i z).2.2
  · intro i r cap
    exact common _ (mono Crt word s U cap (shifted Crt word row i r))


def band (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top x:ℕ) (Q:Jet):Prop:=
  Q∈rectEvaluated Crt word s (top-1) (fun _=>x)

def Force (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top x:ℕ) (G:Jet):Prop:=
  ∀ (U:Fin 2→ℕ), (∀i,U i≤x)→ ∀ W, W<top→∀P∈rectComplete Crt word s W U,
    G^power top h W ∣ centerEval P

theorem forced (hp:0<h) (small:s.U<K1.p) (ir:Irreducible f) (us:UsesSeed f)
    (all:∀Q:Jet,band Crt word s top x Q→f∣Q):Force Crt word s top x f:=by
  intro U lim W lt
  apply power_prime hp lt Crt word s U ir us small
  intro Q mem
  apply all
  unfold band
  have sl:rectEvaluated Crt word s (top-1) U≤rectEvaluated Crt word s (top-1) (fun _=>x):=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R hr
    exact ⟨hr.1,fun j u a e nz i=>(hr.2 j u a e nz i).trans (lim i)⟩
  exact sl mem

theorem Force.mul {A B:Jet} (left:Force Crt word s top x A)
    (right:Force Crt word s top x B) (rel:IsRelPrime A B):Force Crt word s top x (A*B):=by
  intro U lim W lt P mem
  rw [mul_pow]
  exact rel.pow_left.pow_right.mul_dvd (left U lim W lt P mem) (right U lim W lt P mem)

def moving (P:Jet) (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top x:ℕ):Stock P where
  forced G:=Force Crt word s top x G ∧ (G=1∨(G≠0 ∧ 0<G.natDegree ∧ 0<seedDegree G))
  unit:=⟨fun _ _ _ _ _ _=>by simp,Or.inl rfl⟩
  join:=by
    let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
    let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
    let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
    intro G f gd fd ir nf gf ff
    have cp:IsRelPrime G f:=(ir.isRelPrime_iff_not_dvd.mpr nf).symm
    refine ⟨gf.1.mul ff.1 cp,Or.inr ?_⟩
    obtain ⟨fn,sl,sd⟩:=ff.2.resolve_left (fun e=>ir.not_isUnit (e ▸ isUnit_one))
    have gn:G≠0:=fun e=>nf (e ▸ dvd_zero _)
    rw [natDegree_mul gn fn,seedDegree_mul gn fn]
    exact ⟨mul_ne_zero gn fn,by omega,by omega⟩

theorem moving_test (hp:0<h) (small:s.U<K1.p):
    Stage.Test P (moving P Crt word s top x) (band Crt word s top x):=by
  intro f ir fd us sl all
  refine ⟨forced hp small ir us all,Or.inr ⟨ir.ne_zero,sl,?_⟩⟩
  obtain ⟨j,i,ne⟩:=us
  exact ne.trans_le ((seedDegree_le ..).mp le_rfl j i)

end Layer89
end
