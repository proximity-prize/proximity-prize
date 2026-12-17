import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

theorem Point39.pePricea128G (T : ℤ) (bound : 128 ≤ T) : ValidE50 T auxSpecE45 ⟨78,124,0,118,113,75,7,0,0,36,243,330,6,0,6⟩ 7 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ze : e+i+v ≤ 1 := by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    simp only [Zero,auxSpecE45] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,hs,bi,hz,re,qn,vrw,vw,ct,l1,y1]
    · linarith only [hc,hi,hs,bi,re,qn,vrw,vw,ct,l1,z1,y1]
    · linarith only [lo,hc,hL,en,vn,iv,hr,bi,hz,qn,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,hr,hs,bi,so,qn,qh,vre,vrw,ct,z1,y1]
    · linarith only [lo,hc,hL,hr,hs,bi,so,hz,qn,qh,vre,vrw,ct,y1]
    · have zk : e+2*v ≤ K+i := by
        clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
        by_cases iz : i=1 <;> by_cases vv : v=1 <;> by_cases neg : w<0 <;> omega
      have zw : e ≤ K+w+i := by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
      linarith only [hc,hL,hi,bi,so,hz,qn,vw,ct,y1,zk,zw]
    · linarith only [lo,hc,hL,eu,hs,so,qn,qh,ze,vre,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,eu,hs,so,hz,qn,qh,ze,vre,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    simp only [auxSpecE45,zero_mul,add_zero] at fy
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [lo,hc,hL,eu,hi,iv,hK,bi,hz,re,reH,fy,alt]
    · linarith only [lo,hc,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg]
    · linarith only [lo,hc,hL,eu,hi,b0,so,hz,va,re,hG,reH,fy,alt,arg]
    · linarith only [lo,hc,eu,hi,b0,so,hz,va,re,hG,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,eu,hi,iv,b0,so,hz,va,re,residual,reH,fy,alt]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,me,ge,mb,mt,ny]
      · have nex : 3*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,iv,b0,so,hz,ke,reV,me,mb,mt,ny,nex]
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,ge,mb,mt,nl,ny]
      · have nex : 2*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,iv,b0,so,hz,ke,reV,mb,mt,nl,ny,nex]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,me,mb,mt,ny]
      · have nex : 1*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,iv,b0,so,hz,ke,reV,me,mb,mt,ny,nex]
      · linarith only [lo,hc,hL,eu,hi,hs,bi,so,hz,va,ke,reV,me,ge,mb,ny]
      · linarith only [hc,hi,hr,hs,bi,so,hz,ke,reV,ge,nl,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,hs,so,hz,va,ke,l0,reV,ge,gc,mb,ny,mG]
      · linarith only [lo,eu,hi,hs,so,hz,ke,l0,reV,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,hs,so,hz,ke,reV,me,ge,gc,mb,ny,mL]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,so,hz,va,ke,l0,reV,ge,gc,mb,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,b0,so,hz,ke,reV,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hi,hr,hs,bi,so,hz,ke,reV,ge,gc,mb,ny,mL]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,auxSpecE45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,eu,hs,b0,so,hz,va,qn,qh,geq,k2,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,eu,ha,hs,b0,so,hz,va,qn,qh,geq,ge,arg,ny]
      · linarith only [lo,hc,eu,ha,hs,b0,so,hz,va,qn,qh,geq,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,eu,hs,b0,so,hz,va,qn,qh,geq,k2,ge,arg,ny]
      · linarith only [lo,hc,hL,eu,b0,so,hz,va,re,qn,qh,geq,k2,ge,arg,ny]
      · linarith only [lo,hc,hL,eu,hi,ha,b0,hz,va,qn,qh,geq,k4,ge,arg,ny]
      · linarith only [lo,hc,eu,iv,bi,hz,va,qh,geq,k1,k3,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,eu,b0,so,hz,va,qn,qh,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,ge,gc]
      · linarith only [lo,hL,eu,b0,so,hz,va,re,qn,qh,geq,k1,k2,ny,gc,arg]
      · linarith only [lo,hc,hL,b0,so,hz,va,re,qn,qh,wr,geq,k1,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      linarith only [lo,hL,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,gc,gc2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
