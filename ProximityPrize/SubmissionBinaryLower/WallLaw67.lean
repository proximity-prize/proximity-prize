import ProximityPrize.SubmissionBinaryLower.WallPrice63
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
def fee65 (G e:ℤ):ℤ:=if 0<G then e else 0
def sizes65 (H:ℤ):Prop:=H=16∨H=32∨H=64∨H=128∨H=256∨512≤H
/-- The loss at an ordinary place is constrained by the actual power of
the second numerator. At levels nine and above we keep the strictly
negative degree of the logarithmic derivative in the global estimate. -/
def wallPrice65 (H K r _w G e c L i v:ℤ):Prop :=
 (H=16 ∨ H=32 → 403*v-256*i≤44*K+289*r-198*G-179*e+120*c+33*L) ∧
 (H=64 → 12*v-2*i≤2*K+8*r-6*G+1*e+4*c+1*L+3*fee65 G e ∧
  135*v-16*i≤16*K+95*r-66*G-108*e+40*c+11*L+89*fee65 G e ∧
  42*v-3*i≤3*K+18*r-12*G-20*e+8*c+2*L) ∧
 (H=128 → 220*v-151*i≤25*K+156*r-108*G-181*e+66*c+18*L+224*fee65 G e ∧
  136*v-101*i≤15*K+97*r-66*G-108*e+40*c+11*L) ∧
 (H=256 → 134*v-98*i≤15*K+96*r-66*G-60*e+40*c+11*L) ∧
 (H=512 → 477*v-52*i≤52*K+342*r-234*G-318*e+142*c+39*L) ∧
 (1024≤H → 98*v-11*i≤11*K+70*r-48*G-81*e+30*c+8*L)
theorem wallPrice65.increase {u:ℤ} (q:wallPrice65 H K r w G e c L i v) (hu:0≤u) :
  wallPrice65 H K r w G e c (L+u) i v:=by
 refine ⟨fun h=>?_,fun h=>⟨?_,?_,?_⟩,fun h=>⟨?_,?_⟩,fun h=>?_,fun h=>?_,fun h=>?_⟩
 ·linarith only[q.1 h,hu]
 ·linarith only[(q.2.1 h).1,hu]
 ·linarith only[(q.2.1 h).2.1,hu]
 ·linarith only[(q.2.1 h).2.2,hu]
 ·linarith only[(q.2.2.1 h).1,hu]
 ·linarith only[(q.2.2.1 h).2,hu]
 ·linarith only[q.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2 h,hu]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
