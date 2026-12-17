import ProximityPrize.SubmissionBinaryLower.JSplit52

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section


namespace Narrow52
variable {F:Type} [Field F]


variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high5
local notation "Lo" => linear η low5
attribute [local irreducible] linear

private theorem packed (f:Frame S 128 16384 Hi Lo p)
    (de:S.e.natDegree≤130) (dp:p.natDegree≤130):
    Packed S 1 0 130 Hi ∧ Packed S 1 0 130 1:=by
  constructor
  · refine ⟨here S.e*C Hi-here p,?_,?_⟩
    · apply (natDegree_sub_le _ _).trans
      refine max_le (natDegree_mul_le.trans ?_) ((here_deg _).trans dp)
      rw [natDegree_C,add_zero]
      exact (here_deg _).trans de
    intro R _ _ σ x y nil hJ hU he
    rw [f.ej,eval₂_add,eval₂_mul] at hJ
    rw [map_sub,map_mul,see_here,see_here,see_eval,pow_zero,one_mul,pow_one]
    change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_
    rw [f.high R σ x y]
    linear_combination hJ
  refine ⟨here S.e,(here_deg _).trans de,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,mul_one,pow_one,pow_zero,one_mul,see_here]

private theorem mix [CharP F 2] (f:Frame S 128 16384 Hi Lo p)
    (de:S.e.natDegree≤130) (dp:p.natDegree≤130)
    (no: ¬ Cut S 11800) {B D W:F[X]} (dB:B.natDegree≤390) (dD:D.natDegree≤390)
    (e₂:B*Hi+D=W*S.U):p*B=S.e*D:=by
  by_contra n
  apply no
  refine ⟨1,by decide,p*B-S.e*D,sub_ne_zero.mpr n,?_,?_⟩
  · apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · exact natDegree_mul_le.trans_lt ((Nat.add_le_add dp dB).trans_lt (by decide))
    exact natDegree_mul_le.trans_lt ((Nat.add_le_add de dD).trans_lt (by decide))
  intro R _ _ σ x y nil hJ hU he
  rw [pow_one] at nil
  have z:p*B-S.e*D=S.J*B-S.e*W*S.U:=by rw [f.ej];linear_combination -S.e*e₂
  rw [nil,add_zero,z,map_sub,map_mul,map_mul]
  have hv:(eval₂RingHom σ x) S.J=0:=hJ
  have hu:(eval₂RingHom σ x) S.U=0:=hU
  rw [hv,hu,zero_mul,mul_zero,sub_zero]

variable [CharP F 2] [PerfectRing F 2]
private theorem narrow (f:Frame S 128 16384 Hi Lo p)
    (de:121≤S.e.natDegree) (hi:S.e.natDegree≤130) (dp:p.natDegree≤130)
    (no: ¬ Cut S 11800) {A B C₀ D:F[X]}
    (dA:A.natDegree≤390) (dB:B.natDegree≤390) (dC:C₀.natDegree≤390) (dD:D.natDegree≤390)
    (eq:(A*Hi+C₀)*S.U=(B*Hi+D)*S.e^S.ℓ):A=0 ∧ B=0 ∧ C₀=0 ∧ D=0:=by
  have ex:S.e^S.ℓ∣A*Hi+C₀:= f.redU.symm.dvd_of_dvd_mul_right ⟨B*Hi+D,by rw [eq,mul_comm]⟩
  obtain ⟨W,hw⟩:=ex
  rw [mul_comm (S.e^S.ℓ)] at hw
  have hx:B*Hi+D=W*S.U:=by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw [←eq,hw]
    ring
  have dh:(Hi).natDegree=16384:=linear_degree η high5 14 (by decide) (by decide +kernel)
  have nh:Hi≠0:=by intro z;rw [z,natDegree_zero] at dh;omega
  by_cases wn:W=0
  · have low (a c:F[X]) (dc:c.natDegree≤390) (he:a*Hi+c=0):a=0∧c=0:=by
      by_cases az:a=0
      · exact ⟨az,by simpa [az] using he⟩
      have dl:c.natDegree<(a*Hi).natDegree:=by rw [natDegree_mul az nh,dh];omega
      have d':=(natDegree_add_eq_left_of_natDegree_lt dl)
      rw [he,natDegree_zero,natDegree_mul az nh,dh] at d'
      omega
    rw [wn,zero_mul] at hw hx
    obtain ⟨a,c⟩:=low A C₀ dC hw
    obtain ⟨b,d⟩:=low B D dD hx
    exact ⟨a,b,c,d⟩
  have an:A≠0:=by
    intro z
    rw [z,zero_mul,zero_add] at hw
    rw [hw,natDegree_mul wn (pow_ne_zero _ f.en),natDegree_pow,f.len] at dC
    omega
  rw [f.len] at hw
  exact False.elim (projected η dA dB dC dD de an wn f.en hw hx
    (by rw [f.eu,f.len]) (mix η f hi dp no dB dD hx))

private theorem independent (f:Frame S 128 16384 Hi Lo p)
    (de:121≤S.e.natDegree) (hi:S.e.natDegree≤130) (dp:p.natDegree≤130)
    (no: ¬ Cut S 11800)
    (w:Bool × Bool × Fin (390+1) → F) (hn:w≠0):
    (∑ i, C (w i)*square Hi 1 S.U (S.e^S.ℓ) 390 i)≠0:=by
  let r (i j : Bool) := row (fun t => w (i,j,t))
  let g (i : Bool) := ∑ j, pick S.U (S.e^S.ℓ) j * r i j
  have eq:(∑ i, C (w i)*square Hi 1 S.U (S.e^S.ℓ) 390 i)=∑ i,pick Hi 1 i*g i:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold r row
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold square
    ring
  rw [eq]
  intro z
  simp only [g,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z
  have rd (i j:Bool):(r i j).natDegree≤390:=row_deg _
  obtain ⟨a,b,c,d⟩:=narrow η f de hi dp no (rd true true)
    (show (-(r true false)).natDegree≤390 by rw [natDegree_neg];exact rd _ _)
    (rd false true)
    (show (-(r false false)).natDegree≤390 by rw [natDegree_neg];exact rd _ _)
    (by linear_combination z)
  have zr:∀ i j,r i j=0:=by
    rintro (_|_) (_|_)
    · exact neg_eq_zero.mp d
    · exact c
    · exact neg_eq_zero.mp b
    exact a
  apply hn
  funext ⟨i,j,t⟩
  exact row_zero _ (zr i j) t

theorem price32 (f:Frame S 128 16384 Hi Lo p)
    (lo:15808≤S.U.natDegree) (hi:S.U.natDegree<16768)
    (gap:S.U.natDegree<16000+128*S.e.natDegree):Cut S 11800:=by
  have t:=f.top
  have de:S.e.natDegree≤130:=by omega
  have dp:p.natDegree≤130:=by omega
  obtain ⟨ph,po⟩:=packed η f de dp
  have dh:(Hi).natDegree=16384:=linear_degree η high5 14 (by decide) (by decide +kernel)
  have nh:Hi≠0:=by intro z;rw [z,natDegree_zero] at dh;omega
  by_cases sm:S.e.natDegree≤120
  · let T:=S.U.natDegree-128*S.e.natDegree
    have dt:S.U.natDegree=128*S.e.natDegree+T:=by unfold T;omega
    have tl:448≤T:=by omega
    have tu:T≤15872:=by omega
    have u:Axis S 1 0 130 0 16384:=
      ⟨⟨1,one_ne_zero,natDegree_one,po⟩,⟨_,nh,dh,ph⟩⟩
    obtain ⟨_,v⟩:=f.axes rfl dt le_rfl
    apply grid u v (flat S) 1 1 0 390 3 _ (by decide) (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hj:j.val=0∨j.val=1:=by omega
      have hj':j'.val=0∨j'.val=1:=by omega
      rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
        simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  by_contra no
  obtain ⟨_,_,pu,pe⟩:=f.pack le_rfl
  let P:=square Hi 1 S.U (S.e^S.ℓ) 390
  have pk (z):Packed S 1 S.ℓ (130+390) (P z):=by
    have a:Packed S 1 0 130 (pick Hi 1 z.1):=by unfold pick;split;exact ph;exact po
    have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pe
    simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
      (show 130+0+z.2.2.val ≤ 130+390 by omega)
  have top (z):(P z).natDegree≤16384+S.U.natDegree+390:=by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      apply Nat.add_le_add
      · unfold pick
        split
        · exact dh.le
        simp
      unfold pick
      split
      · exact le_rfl
      rw [natDegree_pow,f.len]
      omega
    rw [natDegree_X_pow];omega
  have count:(130+390+1)*3 < Fintype.card (Bool × Bool × Fin (390+1)):=by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    decide
  obtain ⟨q,hq,dq,cut⟩:=interpolateWith S P 1 S.ℓ (130+390) 3 _ pk top
    (independent η f (by omega) de dp no) (by rw [f.len];decide) count
  exact no ⟨3,by decide,q,hq,by omega,cut⟩


end Narrow52
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
