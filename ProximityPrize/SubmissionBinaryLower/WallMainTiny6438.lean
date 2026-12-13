import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main36_tiny_e (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1) (small : H ≤ 128)
    (range : Window6436.low.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hmc : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c))
    (hw : r<w) (hwr : w=2*G+a-r) (h2r : w≤2*r+i-4*v)
    (h5 : 5*w≤4*G+4*r-2*e+5*i+2)
    (hmt : 2*H≤G → -2*H ≤ V)
    (hmt2 : G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤L) ∨ 11*H≤4*(K-r+w))
    (hmt3 : G=3*H → 4*(K-r+w)≤15*H ∨ (4*(K-r+w)=16*H ∧ 0≤L ∧ -H≤X) ∨ 17*H≤4*(K-r+w))
    (ht : G=H →
       (4*(K-r+w)=0*H ∧ 0≤L ∧ -H≤X ∧ -4*H≤V) ∨
       (4*(K-r+w)=1*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=2*H ∧ 0≤L ∧ -2*H≤V) ∨
       (4*(K-r+w)=3*H ∧ -2*H≤V) ∨
       (4*(K-r+w)=4*H ∧ 0≤L ∧ -H≤X ∧ -4*H≤V) ∨
       (4*(K-r+w)=5*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=6*H ∧ 0≤L ∧ -2*H≤V) ∨ 7*H≤4*(K-r+w))
    (hV : -4*H ≤ V) :
    0 ≤ 188*K+170*r-100*w-101*G-74*e+15*c+11*L+15*X+3*V+12*z-421*v+564*i-89*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at range
  have m16 : H%16=0 := by clear * - range; omega
  have heights : H=16 ∨ H=32 ∨ H=64 ∨ H=128 := by clear * - range small; omega
  clear range
  let s := 2*K-w+3*i-4*v-b
  let y := 3*r-2*G
  have hs0 : 0 ≤ s := by unfold s; linarith only [so]
  have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
  have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
  have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
  have hy3 : 3*(a-i)+e ≤ 2*y := by
    clear * - py hy hy' ha hi hv he src
    clear_value y
    by_cases h : i=1
    · have := src h
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
      rcases av with av|av|av|av|av <;> omega
    have iz : i=0 := by omega
    omega
  have ext : e+b ≤ s+a+i := by
    have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    clear * - par hs0 ha hi hv he b0 bi
    clear_value s
    omega
  have va : v=1 → a=1 := fun h => (hv1 h).1
  have all : 3*(188*K+170*r-100*w-101*G-74*e+15*c+11*L+15*X+3*V+12*z-421*v+564*i-89*b) =
      13*G-18*a+176*y+282*s-222*e-135*v+846*i+15*b+45*c+33*L+45*X+9*V+36*z := by
    unfold y s
    linear_combination -18*hwr
  have identity : 6*s = 10*y-16*G+3*(4*(K-r+w))-18*a-24*v+18*i-6*b := by
    unfold y s
    linear_combination -18*hwr
  have tight (n : ℤ) (nn : n=7 ∨ n=1) (eq : 6*s=10*y-n*H-18*a-24*v+18*i-6*b) :
      (if n=7 then 24*H else 12*H)+1110*e ≤ 1938*s+1494*a+1437*v+2646*i+603*b := by
    clear * - eq nn heights he small ha b0 bi hi hv hs0 py va ext
    clear_value s y
    have cap : (if n=7 then 24*H else 12*H) ≤ 3072 := by split <;> omega
    by_cases sb : 3 ≤ s
    · linarith only [cap,sb,he.2,small,ha,b0,hi,hv.1]
    by_cases ab : 3 ≤ a
    · linarith only [cap,ab,he.2,small,hs0,b0,hi,hv.1]
    have ss : s=0 ∨ s=1 ∨ s=2 := by clear * - sb hs0;omega
    have aa : a=0 ∨ a=1 ∨ a=2 := by clear * - ab ha;omega
    have ib : (i=0 ∧ b=0 ∧ v=0) ∨ (i=0 ∧ b=0 ∧ v=1) ∨ (i=1 ∧ b=0 ∧ v=0) ∨ (i=1 ∧ b=1 ∧ v=0) := by
      clear * - hi hv b0 bi
      omega
    clear cap
    rcases nn with n0|n0 <;> subst n <;> simp only [↓reduceIte,show (1:ℤ) ≠ 7 by decide] <;>
      rcases heights with hh|hh|hh|hh <;> subst H <;>
      rcases ss with st|st|st <;> subst s <;>
      rcases aa with at'|at'|at' <;> subst a <;> first | omega | (rcases ib with ⟨ii,bb,vv⟩|⟨ii,bb,vv⟩|⟨ii,bb,vv⟩|⟨ii,bb,vv⟩ <;> subst i b v <;> omega)
  have far (k : ℤ) (kh : k≥1) (eq : 6*s≥10*y+k*H-18*a-24*v+18*i-6*b) :
      47*(k*H)+18*a+222*e+135*v ≤ 176*y+282*s+846*i+15*b := by
    by_cases vo : v=1
    · have := va vo
      linarith only [eq,vo,this,hy,hi,he.2,bi]
    have vz : v=0 := by clear * - hi hv vo;omega
    linarith only [eq,vz,hy3,ha,hi,bi,he.1]
  rcases hmc with h|h|h|h
  · rcases ht h with u|u|u|u|u|u|u|u
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hc,hH,hs0,ha,hi,hv.1,he.2,b0,ext]
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hc,hH,hs0,ha,hi,hv.1,he.2,b0,ext]
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hc,hH,hs0,ha,hi,hv.1,he.2,b0,ext]
    · have bound := tight 7 (by decide) (by linarith only [identity,h,u.1])
      norm_num at bound
      linarith only [all,identity,h,u,hL,hX,hV,hz,hc,hH,hs0,ha,hi,hv.1,he.2,b0,bound]
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hc,hH,hs0,ha,hi,hv.1,he.2,b0,ext]
    · have bound := tight 1 (by decide) (by linarith only [identity,h,u.1])
      norm_num at bound
      linarith only [all,identity,h,u,hL,hX,hV,hz,hc,hH,hs0,ha,hi,hv.1,he.2,b0,bound]
    · have eq : 6*s=10*y+2*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
      have aux : 95*H+18*a+222*e+135*v ≤ 176*y+282*s+846*i+15*b := by
        by_cases vo : v=1
        · have := va vo
          linarith only [eq,vo,this,hy,hi,he.2,bi,small]
        have vz : v=0 := by clear * - hi hv vo;omega
        by_cases big : 2 ≤ y
        · linarith only [eq,vz,hy3,big,hi,bi,he.1,small]
        clear * - eq vz py hy hy3 big he ha hi hv b0 bi heights
        clear_value s y
        have yy : y= -1 ∨ y=0 ∨ y=1 := by omega
        rcases yy with yy|yy|yy <;> subst y <;> rcases heights with hh|hh|hh|hh <;> subst H <;> omega
      linarith only [all,h,u,hX,hz,hc,aux]
    · have bound := far 5 (by decide) (by linarith only [identity,h,u])
      linarith only [all,h,hL,hX,hV,hz,hc,hH,bound]
  · have vm := hmt (by linarith only [h.1,hH])
    rcases hmt2 h.1 with u|u|u
    · linarith only [all,identity,h,u,hL,hX,vm,hz,hH,hs0,ha,hi,hv.1,he.2,b0]
    · linarith only [all,identity,h,u,hL,hX,vm,hz,hH,hs0,ha,hi,hv.1,he.2,b0]
    · have bound := far 1 (by decide) (by linarith only [identity,h.1,u])
      linarith only [all,h,hL,hX,vm,hz,hH,bound]
  · have vm := hmt (by linarith only [h.1,hH])
    rcases hmt3 h.1 with u|u|u
    · linarith only [all,identity,h,u,hL,hX,vm,hz,hH,hs0,ha,hi,hv.1,he.2,b0]
    · linarith only [all,identity,h,u,hL,hX,vm,hz,hH,hs0,ha,hi,hv.1,he.2,b0]
    · have bound := far 3 (by decide) (by linarith only [identity,h.1,u])
      linarith only [all,h,hL,hX,vm,hz,hH,bound]
  · have vm := hmt (by linarith only [h.1,hH])
    linarith only [all,h,hy3,ha,he.2,hi,hv.1,hv.2,b0,hL,hX,vm,hz,hH,hs0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
