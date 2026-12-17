import ProximityPrize.SubmissionBinaryLower.JointCross51
import ProximityPrize.SubmissionBinaryLower.JointFinal51
import ProximityPrize.SubmissionBinaryLower.JointNev51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6444Field ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "emb" => (algebraMap BF64 K)
noncomputable section
theorem mixed_end51 {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7)
    {S:Source K} {p:K[X]} (f:Frame S (2^(j+2)) (524288/2^j) (hi51 j) (lo51 j) p)
    (F G:Fin 3→K[X]) (rel:sub51 F p S.e=upper51 j*sub51 G p S.e)
    (gn:sub51 G p S.e≠0) (bd:max S.e.natDegree p.natDegree≤limit51 j)
    (W:K[X]) (wn:W≠0)
    (fg:hat51 j F=(lower51 j*S.e+p)*W) (gg:hat51 j G=S.e*W)
    (cases51: ((∀i,(F i).natDegree≤2) ∧ (G 0).natDegree≤1 ∧
       (G 1).natDegree=0 ∧ (G 2).natDegree=0 ∧ W.natDegree≤12 ∧
       2*max p.natDegree S.e.natDegree≤(upper51 j).natDegree+6) ∨
       ((F 0).natDegree≤1 ∧ (F 1).natDegree≤1 ∧ F 2=0 ∧
        (G 0).natDegree≤1 ∧ (G 1).natDegree=0 ∧ G 2=0 ∧ W.natDegree≤4)) : False:=by
  rcases hj with rfl|hi
  · rcases cases51 with quad|lin
    · obtain ⟨h1,h2,h0⟩:=quadG51 F G W fg gg quad.2.2.1 quad.2.2.2.1 quad.2.2.2.2.1 quad.2.2.2.2.2
      exact finalG51 f F G rel gn bd W wn fg gg (.inl quad) h1 h2 h0
    obtain ⟨h1,h2,h0⟩:=linearG51 f F G rel gn bd W fg gg lin
    exact finalG51 f F G rel gn bd W wn fg gg (.inr lin) h1 h2 h0
  rcases cases51 with ⟨_,_,d1,d2,dw,top⟩|⟨_,_,z,_,d1,gz,dw⟩
  · exact highJoint51 hi f F G bd W wn fg gg d1 d2 dw (.inl top)
  · exact highJoint51 hi f F G bd W wn fg gg d1 (by rw [gz,natDegree_zero]) (by omega) (.inr z)
theorem mixed_ne51 {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7)
    {S:Source K} {p:K[X]} (f:Frame S (2^(j+2)) (524288/2^j) (hi51 j) (lo51 j) p)
    (F G:Fin 3→K[X]) (rel:sub51 F p S.e=upper51 j*sub51 G p S.e)
    (gn:sub51 G p S.e≠0) (bd:max S.e.natDegree p.natDegree≤limit51 j)
    {s:ℕ} (df:∀i,(F i).natDegree≤s) (dg:∀i,(G i).natDegree≤s)
    (sm:s<max S.e.natDegree p.natDegree) : aux51 j F G p S.e≠0:=by
  exact mixed_reduce51 hj f (mixed_end51 hj f) F G rel gn bd

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
