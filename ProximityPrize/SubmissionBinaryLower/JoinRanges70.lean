import ProximityPrize.SubmissionBinaryLower.ScoreBands69
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39
set_option maxHeartbeats 2700000
theorem rangeJoin70 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x)
    (level:Levels53 P) (hp:128≤P) :
 (y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨
 (y=512∧j≤128∧z=0∧c≤0) ∨
 (y≤2048∧2*j+400≤y) ∨
 (2304≤y∧2*j+1370≤y) ∨
 7936≤y ∨
 (256≤(P:ℚ)∧1024≤y∧2*j+896≤y) ∨
 (256≤(P:ℚ)∧4096≤y∧256*j≤524288+z):=by
 have cases70:P=128 ∨ 256≤P:=by unfold Levels53 at level;omega
 rcases cases70 with h|h
 ·rcases band.price128 h with a|⟨r,_,b⟩|⟨r,_,b⟩|⟨r,_,b⟩|⟨r,_,b⟩|⟨r,_,b⟩|⟨r,_,b,_⟩|⟨r,b,_⟩|a
  ·rcases band.p128 h with t|⟨r,_,v,w⟩|⟨r,_⟩|⟨r,_⟩|⟨r,_⟩|r
   ·exact .inl t
   ·exact .inr (.inl ⟨r,by linarith only[(band.envelope128 h).1 r],v,w⟩)
   all_goals linarith only[a,r]
  ·exact .inr (.inr (.inl ⟨by linarith only[r],by linarith only[r,b]⟩))
  ·exact .inr (.inr (.inl ⟨by linarith only[r],by linarith only[r,b]⟩))
  ·exact .inr (.inr (.inl ⟨by linarith only[r],by linarith only[r,b]⟩))
  ·exact .inr (.inr (.inl ⟨by linarith only[r],by linarith only[r,b]⟩))
  ·exact .inr (.inr (.inl ⟨by linarith only[r],by linarith only[r,b]⟩))
  ·exact .inr (.inr (.inl ⟨by linarith only[r],by linarith only[r,b]⟩))
  ·exact .inr (.inr (.inr (.inl ⟨r,b⟩)))
  ·exact .inr (.inr (.inr (.inr (.inl a))))
 have p:256≤(P:ℚ):=by exact_mod_cast h
 rcases range256next69 band level h with ⟨r,b,t,u,_⟩|t|t
 ·exact .inr (.inl ⟨r,by linarith only[b],t,u⟩)
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨p,t⟩)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr ⟨p,t,band.fine256 h⟩)))))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39
theorem rangeJoin32x70 {z y j c x:ℚ} (band:Band53 32 z y j c x):
 y≤2432 ∨ (2496≤y ∧ y≤7040 ∧ 4*j≤3*y) ∨ 32768≤y ∨ (7040<y ∧ 20*j≤11*y):=by
 rcases band.medium68 rfl with s|u|m
 ·exact .inl s
 ·rcases band.layer32 rfl with r|r|r
  ·linarith only[u,r]
  ·exact .inr (.inr (.inl r))
  ·exact .inr (.inr (.inr ⟨u,r⟩))
 ·exact .inr (.inl m)
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
