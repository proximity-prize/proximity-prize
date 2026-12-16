import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
import ProximityPrize.SubmissionBinaryLower.GroupOfJINative45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

def twoSpec : Spec := ⟨-2,0,-2,-2,-2,-2,0,3,-2,-2,-2,-2,-1,1,-2,-2,-2,true,0,0⟩
def twoWeight : Weight := ⟨97,150,111,32,99,63,0,0,0,22,291,328,0,0,11⟩

theorem twoInfo {m b ν y z : ℤ} (h : FifthJet.Trial.Skip41 m b ν y) (no : m=1 → b≠6) :
    Info twoSpec m b ν y z := by
  obtain ⟨lo,p,q⟩ := h
  constructor <;> try simp [twoSpec]
  all_goals grind

theorem twoValid (t : Window) (high : ∀ H, t.bound H → 32≤ H) : Valid t twoSpec twoWeight := by
  constructor
  · intro K r w e v i a H c L X Y b z q range b0 bi so src hz hsp mod16 hw hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have H64 := high _ range
    simp only [Weight.localPrice,twoWeight,zero_mul,add_zero,zero_add,sub_zero] 
    simp only [Point39.Zero,twoSpec,zero_mul,zero_add,add_zero] at cost
    have vre : e≤ r := by clear * - hr hp he; omega
    have vrw : 2*v-i ≤ r-w := by clear * - hi hv hw hv3; omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have even : K-r+w=0 → e+2*v-i ≤ K := by
      intro tm
      clear * - tm he hv hi hp so b0 vk hv3 src hr
      by_cases vv : v=1
      · have := hv3 vv; omega
      by_cases ii : i=1
      · have := src ii;omega
      omega
    rcases cost with h|h|h|h|h|h|h|h
    · have he' := even h.1
      linarith only [vre,vrw,vk,he',h,hc,hz,hi,hv.1]
    · have he' := even h.1
      linarith only [vre,vrw,vk,he',h,hc,hz,hi,hv.1]
    all_goals linarith only [h,H64,vre,vrw,vk,vw,hr,hz,hi,hc,he.2,hv.1]
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have H64 := high _ range
    simp only [Weight.localPrice,twoWeight,zero_mul,add_zero,zero_add,sub_zero]
    simp only [twoSpec,zero_mul,add_zero] at hY
    have rG : G≤ r := by clear * - hcase ha hw hG hH hi hv; omega
    linarith only [hY,H64,rG,hw,hG,so,hi,hv,hz,hc,b0,he.2]
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have H64 := high _ range
    simp only [Weight.localPrice,twoWeight,zero_mul,add_zero,zero_add,sub_zero]
    simp only [Near,twoSpec] at hN
    obtain ⟨M,hM,_,_,_,hY0,hY1⟩ := hN
    have good : 0 ≤ 97*K+150*r-111*w-99*e-291*v+328*i := by
      have hre : e ≤ r := by clear * - he hr hp; omega
      have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
      by_cases vv : v=1
      · have ge : 3≤ r := by clear * - vv hv3 hp;omega
        linarith only [vv,ge,he.2,hi,hkw,hs3]
      have vi : v=0 := by clear * - vv hv hi;omega
      linarith only [hre,vi,hkw,hr,hs3,hi]
    rcases hG with h|h|h
    · rcases hY1 h with p|p|p|p
      · rcases hM with hm|hm <;> linarith only [hm,p,h,hkw,H64,ha,hs3,hc,hz,hi,hv,he.2]
      · rcases hM with hm|hm <;> linarith only [hm,p,h,hkw,H64,ha,hs3,hc,hz,hi,hv,he.2]
      · rcases hM with hm|hm <;> linarith only [hm,p,h,hkw,H64,ha,hs3,hc,hz,hi,hv,he.2]
      · linarith only [p,good,h,hz,hc,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      linarith only [good,h,hY,hz,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      linarith only [good,h,hY,hz,hH]
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have H64 := high _ range
    simp only [Weight.localPrice,twoWeight,zero_mul,add_zero,zero_add,sub_zero]
    simp only [Main,twoSpec] at hmt ht
    have hx : H=32 ∨ H=64 ∨ 128≤ H := by
      clear * - range H64
      cases t <;> simp only [Window.bound] at range <;> omega
    rcases hmc with h|h|h|h
    · rcases ht h with p|p|p|p|p|p|⟨_,_,_,bad⟩|p
      all_goals try cases bad
      all_goals
        first
        | linarith only [p,h,hwr,h2r,h5,so,H64,ha,hi,hv,b0,hc,hz,he.2]
        | clear * - p h hwr h2r h5 so H64 ha hi hv b0 hc hz he hp hx hv1
          rcases hx with hh|hh|hh
          all_goals try linarith
          all_goals
            have flags : (i=0 ∧ v=0) ∨ (i=1 ∧ v=0) ∨ (i=0 ∧ v=1) := by omega
            rcases flags with flags|flags|flags <;> by_cases afl : a≤1
            all_goals
              first
              | linarith
              | by_cases eq : a=0 <;> omega
    all_goals
      have hY := hmt (by clear * - h hH;omega)
      linarith only [h,hY,hwr,h2r,so,H64,ha,hi,hv,b0,hz,he.2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
