import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main37_tiny34_d (q : Point6435 K r w e v i a H G c L X)
    (hm16 : H%16=0) (hvE : v=1 → e=1)
    (lo : Window6436.low.bound H) (range : H ≤ 128) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hmc : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c))
    (hw : r<w) (hwr : w=2*G+a-r) (h2r : w≤2*r+i-4*v)
    (h5 : 5*w≤4*G+4*r-2*e+5*i+2)
    (hmt : 2*H≤G → -2*H ≤ V)
    (hmt2 : G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤L) ∨ 11*H≤4*(K-r+w))
    (hmt3 : G=3*H → 4*(K-r+w)≤15*H ∨ (4*(K-r+w)=16*H ∧ 0≤L ∧ -H≤X) ∨ 17*H≤4*(K-r+w))
    (ht : G=H →
       (4*(K-r+w)=0*H ∧ 0≤L ∧ -H≤X ∧ 2*H≤V) ∨
       (4*(K-r+w)=1*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=2*H ∧ 0≤L ∧ -2*H≤V) ∨
       (4*(K-r+w)=3*H ∧ 4*H≤V) ∨
       (4*(K-r+w)=4*H ∧ 0≤L ∧ -H≤X ∧ 2*H≤V) ∨
       (4*(K-r+w)=5*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=6*H ∧ 0≤L ∧ -2*H≤V) ∨ 7*H≤4*(K-r+w))
    (hV : -2*H ≤ V) :
    0 ≤ 204*K+147*r-95*w-102*G-59*e+12*c+11*L+18*X+2*V+15*z-415*v+577*i-111*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by clear * - lo; omega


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
    have iz : i=0 := by clear * - hi hv h; omega
    omega
  have ext : e+b ≤ s+a+i := by
    have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    clear * - par hs0 ha hi hv he b0 bi
    clear_value s
    omega
  have va : v=1 → a=1 := fun h => (hv1 h).1
  have heights : H=16 ∨ H=32 ∨ H=64 ∨ H=128 := by clear * - lo range; omega
  clear lo
  have all : 3*(204*K+147*r-95*w-102*G-59*e+12*c+11*L+18*X+2*V+15*z-415*v+577*i-111*b) =
      16*G+21*a+140*y+306*s-177*e-21*v+813*i-27*b+36*c+33*L+54*X+6*V+45*z := by
    unfold y s
    linear_combination 21*hwr
  have identity : 6*s = 10*y-16*G+3*(4*(K-r+w))-18*a-24*v+18*i-6*b := by
    unfold y s
    linear_combination -18*hwr
  have h35 : (3*H+177*e ≤ 390*s+273*a+315*v+561*i+57*b) ∨ (s=0 ∧ a≤2 ∧ i=0 ∧ v=0) ∨ (s=1 ∧ a=0 ∧ i=0 ∧ v=0) := by
    clear * - hs0 ha he hi hv b0 range va
    clear_value s
    by_cases h : v=1
    · have := va h
      left; linarith only [this,h,range,he.2,hs0,hi,b0]
    have vz : v=0 := by clear * - hi hv h; omega
    by_cases ii : i=0
    · by_cases big : 2 ≤ s
      · left; linarith only [big,ha,hi,b0,he.2,range,vz]
      by_cases aa : 3 ≤ a
      · left; linarith only [aa,hs0,hi,b0,he.2,range,vz]
      by_cases ss : s=0
      · exact Or.inr (Or.inl ⟨ss,by omega,ii,vz⟩)
      by_cases az : a=0
      · exact Or.inr (Or.inr ⟨by omega,az,ii,vz⟩)
      left; omega
    left; omega
  rcases hmc with h|h|h|h
  · rcases ht h with u|u|u|u|u|u|u|u
    · have aux : 59*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s = 10*y-16*H+0*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
        linarith only [eq,hs0,ha,hi,hv.1,he.2,b0,hl]
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
    · have aux : 17*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s = 10*y-16*H+3*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
        linarith only [eq,hs0,ha,hi,hv.1,he.2,b0,hl]
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
    · have aux : 104*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s = 10*y-16*H+6*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
        linarith only [eq,hs0,ha,hi,hv.1,he.2,b0,hl]
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
    · have aux : 101*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s = 10*y-16*H+9*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
        rcases h35 with good|bad|bad
        · linarith only [eq,good]
        all_goals
          clear * - eq heights py bad he ha b0 bi
          clear_value y s
          rcases heights with hh|hh|hh|hh <;> subst H <;> omega
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
    · have aux : 26*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s = 10*y-16*H+12*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
        linarith only [eq,hs0,ha,hi,hv.1,he.2,b0,hl]
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
    · have aux : 17*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s = 10*y-16*H+15*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
        rcases h35 with good|bad|bad
        · linarith only [eq,good]
        all_goals
          clear * - eq heights py bad he ha b0 bi
          clear_value y s
          rcases heights with hh|hh|hh|hh <;> subst H <;> omega
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
    · have aux : 104*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s = 10*y-16*H+18*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u.1]
        by_cases hv0 : v=1
        · have := va hv0
          linarith only [eq,this,hv0,hy,hi,b0,he.2,range,bi,hl]
        have vz : v=0 := by clear * - hi hv hv0; omega
        by_cases big : 4 ≤ a
        · linarith only [eq,vz,hy',range,he.1,hi,bi,b0,big]
        clear * - eq heights py hy hy' vz he ha b0 bi hi hv big hs0 ext hy3
        clear_value y s
        have aa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
        rcases aa with aa|aa|aa|aa <;> subst a <;> by_cases hh : i=0 <;> by_cases ee : e=0 <;> omega
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
    · have aux : 137*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s ≥ 10*y-16*H+21*H-18*a-24*v+18*i-6*b := by linarith only [identity,h,u]
        by_cases hv0 : v=1
        · have := va hv0
          linarith only [eq,this,hv0,hy,hi,b0,he.2,range,hl,bi]
        have vz : v=0 := by clear * - hi hv hv0; omega
        linarith only [eq,vz,hy',hl,he.1,hi,b0,ha,bi,hy]
      linarith only [all,aux,h,u,hL,hX,hV,hz,hc]
  · rcases hmt2 h.1 with u|u|u
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hl,hs0,ha,hi,hv.1,he.2,b0]
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hl,hs0,ha,hi,hv.1,he.2,b0]
    · have aux : 49*H+177*e+21*v+27*b ≤ 21*a+140*y+306*s+813*i := by
        have eq : 6*s ≥ 10*y+H-18*a-24*v+18*i-6*b := by linarith only [identity,h.1,u]
        by_cases vo : v=1
        · have := va vo
          linarith only [eq,this,vo,hy,hi,b0,he.2,hl,bi]
        have vz : v=0 := by clear * - hi hv vo; omega
        by_cases ay : 4 ≤ y
        · linarith only [eq,vz,hy',hl,he.1,hi,b0,ha,ay,bi]
        clear * - eq py hy hy' vz he ha b0 bi hi hv ay hs0 ext hy3 hl
        clear_value y s
        have yy : y = -1 ∨ y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega
        rcases yy with yy|yy|yy|yy|yy <;> subst y <;> by_cases hh : i=0 <;> omega
      linarith only [all,h,aux,hL,hX,hV,hz]
  · rcases hmt3 h.1 with u|u|u
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hl,hs0,ha,hi,hv.1,he.2,b0,ext]
    · linarith only [all,identity,h,u,hL,hX,hV,hz,hl,hs0,ha,hi,hv.1,he.2,b0]
    · by_cases vo : v=1
      · have := va vo
        linarith only [all,identity,h,u,hL,hX,hV,hz,hl,this,vo,hy,hi,b0,he.2,bi]
      have vz : v=0 := by clear * - hi hv vo; omega
      linarith only [all,identity,h,u,hL,hX,hV,hz,hl,vz,hy',he.1,hi,b0,ha,bi]
  · linarith only [all,h,hy3,ha,he.2,hi,hv.1,hv.2,b0,bi,hL,hX,hV,hz,hl,hs0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
