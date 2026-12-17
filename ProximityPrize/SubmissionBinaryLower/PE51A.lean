import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

theorem Point39.pePricea32 : ValidE50 32 auxSpecE45 ⟨65,64,12,60,125,37,3,1,0,18,132,167,-9,0,3⟩ 1 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ze : e+i+v ≤ 1 := by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    simp only [Zero,auxSpecE45] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,vn,hs,b0,hz,re,qn,vrw,ct,l1,x1,y1]
    · linarith only [hc,hi,vn,hs,b0,re,qn,vrw,ct,l1,x1,z1,y1]
    · linarith only [lo,hc,hL,hX,hi,vn,hr,hs,b0,hz,re,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,re,qh,vrw,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,hz,re,qh,vrw,vw,ct,y1]
    · have zk : e+2*v ≤ K+i := by
        clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
        by_cases iz : i=1 <;> by_cases vv : v=1 <;> by_cases neg : w<0 <;> omega
      have zw : e ≤ K+w+i := by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
      linarith only [hc,hL,hi,vn,hK,b0,hz,qn,ct,x1,y1,zk,zw]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,so,qh,vre,vk,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,so,hz,qn,qh,ze,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    simp only [auxSpecE45,zero_mul,add_zero] at fy
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [lo,hc,hL,hX,eu,hi,iv,hK,b0,so,hz,re,reH,fy,alt]
    · linarith only [lo,hc,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg]
    · linarith only [lo,hc,hL,hX,eu,hi,vn,ha,b0,so,hz,residual,reH,fy,alt,arg]
    · linarith only [lo,hc,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    have nk : e+2*v ≤ K+i := by clear * - hr en eu hi vn iv hp hv3 so ke b0; by_cases vv : v=1 <;> omega
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,ge,mb,mt,ny]
      · have nex : 3*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,b0,so,hz,ke,reV,me,mx,mb,mt,ny,nex]
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,mx,ge,mb,mt,nl,ny]
      · have nex : 2*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,b0,so,hz,ke,reV,mx,mb,mt,nl,ny,nex]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,mb,mt,ny]
      · have nex : 1*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,iv,b0,so,hz,ke,reV,me,mx,ge,mb,mt,ny,nex]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,ke,reV,me,mx,ge,mb,ny]
      · linarith only [hc,hi,vn,b0,hz,re,ke,ww,ge,nl,nx,ny,nk]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,hs,b0,so,hz,ke,x0,reV,ge,gc,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,me,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,ge,gc,mb,ny,mL]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,hz,va,ke,reV,mx,ge,gc,mb,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,b0,so,hz,ke,reV,me,mx,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hi,vn,b0,hz,re,ke,ww,mx,ge,gc,ny,nk,mL,mG]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,auxSpecE45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,eu,ha,hs,b0,so,hz,va,qh,wr,geq,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,eu,vn,ha,hs,b0,hz,qn,qh,geq,k4,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,eu,vn,ha,hs,b0,hz,qn,qh,geq,k4,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,hX,eu,ha,hs,b0,so,hz,qh,geq,k2,k4,ge,arg,ny]
      · linarith only [lo,hc,hL,hX,eu,hs,b0,so,hz,va,qh,wr,k2,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-72 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,eu,hi,vn,b0,hz,up,qn,geq,k4,ge,arg,ny,nx,mc6]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-2*v-43 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc4 : 0 ≤ 3*r-e-a+3*i-2*v-65 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hX,eu,b0,hz,up,qn,geq,k1,k3,ge,arg,ny,nl,mc1,mc4]
      · linarith only [lo,hc,hL,hX,eu,hi,b0,so,hz,va,qh,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,geq,k2,ny,ge,gc]
      · linarith only [lo,hc,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
      · linarith only [lo,hc,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,hX,eu,hi,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
      · linarith only [lo,eu,hi,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg,nl,nx]
      · linarith only [lo,hL,hX,eu,hi,hs,b0,so,hz,va,re,qh,wr,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qh,wr,geq,k2,ny,gc,gc2]

theorem Point39.pePricea64C : ValidE50 64 auxSpecE45 ⟨12,20,0,19,1,13,1,0,0,6,0,72,2,5,1⟩ 2 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    simp only [Zero,auxSpecE45] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,vn,hr,hs,bi,hz,re,qn,vw,l1,y1]
    · linarith only [hc,hi,vn,hr,hs,bi,re,qn,vw,l1,z1,y1]
    · linarith only [lo,hc,hL,en,vn,iv,hr,bi,hz,qn,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,en,vn,hr,hs,bi,qn,qh,vrw,ct,z1,y1]
    · linarith only [lo,hc,hL,en,vn,hr,hs,bi,hz,qn,qh,vrw,ct,y1]
    · have zw : e ≤ K+w+i := by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
      linarith only [hc,hL,hi,vn,hK,bi,hz,qn,vw,ct,y1,zw]
    · linarith only [lo,hc,hL,vn,hr,hs,bi,re,qn,qh,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,vn,hr,hs,bi,hz,re,qn,qh,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    simp only [auxSpecE45,zero_mul,add_zero] at fy
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [hc,hL,en,hi,hr,hK,bi,hz,hG,fy,alt]
    · linarith only [hc,en,hi,hr,hs,bi,hz,hG,fy,alt,arg,argL]
    · linarith only [hc,hL,en,hi,hr,hs,bi,hz,hG,fy,alt,arg]
    · linarith only [hc,hL,en,hi,vn,ha,hs,b0,so,hz,hG,fy,alt,arg]
    · linarith only [hc,en,hi,vn,hs,bi,hz,residual,rG,reH,fy,arg,argL]
    · linarith only [hc,hL,en,hi,hs,bi,hz,hG,hw,rG,fy,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [hc,en,hi,ha,hs,bi,hz,ke,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,hs,bi,hz,ke,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,ha,hs,bi,hz,ke,ge,mb,mt,nl,ny]
      · linarith only [hc,en,hi,hr,hs,bi,hz,ke,me,ge,mb,mt,ny]
      · linarith only [hc,hL,en,hi,hr,ha,hs,bi,hz,ke,me,mb,mt,ny]
      · linarith only [hc,en,hi,hr,hs,bi,hz,ke,me,ge,mb,mt,ny]
      · linarith only [hc,hL,en,hi,hr,ha,hs,bi,hz,ke,me,ge,mb,ny]
      · linarith only [hc,en,hi,hr,hs,bi,hz,ke,ge,nl,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,en,hi,ha,hs,bi,hz,ke,l0,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hr,ha,hs,bi,hz,ke,l0,me,ge,mb,ny]
      · linarith only [hc,en,hi,hs,bi,hz,ke,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hr,hs,bi,hz,ke,me,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,en,hi,hr,ha,hs,bi,hz,ke,l0,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hr,ha,hs,bi,hz,ke,l0,ge,gc,mb,ny]
      · linarith only [hL,en,hi,hr,hs,bi,hz,ke,me,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [en,hi,hr,hs,bi,hz,ke,me,ge,gc,mb,ny]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,auxSpecE45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,en,ha,hs,bi,hz,qn,qh,wr,geq,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,en,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny]
      · linarith only [lo,hc,en,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,en,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny]
      · linarith only [lo,hc,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,arg,ny]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-138 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hi,vn,ha,b0,hz,up,qn,geq,k4,ge,arg,ny,mc6]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-3*v-86 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc5 : 0 ≤ 4*r+2*e-a+i-7*v-174 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,eu,vn,iv,bi,hz,up,qh,geq,ge,arg,ny,nl,mc1,mc5]
      · linarith only [lo,hc,hL,en,ha,hs,bi,hz,qn,qh,geq,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hc,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,ny,ge,gc]
      · linarith only [lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,ny,gc,arg,nl]
      · linarith only [lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg,nl]
      · linarith only [lo,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      linarith only [lo,hc,hL,en,hr,ha,hs,bi,hz,qn,qh,geq,ny,gc,gc2]

theorem Point39.pePricea64L : ValidE50 64 auxSpecE45 ⟨129,133,24,124,259,74,7,2,0,36,270,246,-18,0,6⟩ 2 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ze : e+i+v ≤ 1 := by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    simp only [Zero,auxSpecE45] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,vn,hs,b0,hz,re,qn,vrw,ct,l1,x1,y1]
    · linarith only [hc,hi,vn,hs,b0,re,qn,vrw,ct,l1,x1,z1,y1]
    · linarith only [lo,hc,hL,hX,hi,vn,hr,hs,b0,hz,re,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,hz,re,qh,vrw,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,hz,re,qh,vre,vrw,vw,ct,y1]
    · have zk : e+2*v ≤ K+i := by
        clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
        by_cases iz : i=1 <;> by_cases vv : v=1 <;> by_cases neg : w<0 <;> omega
      have zw : e ≤ K+w+i := by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
      linarith only [lo,hc,hL,vn,hK,b0,hz,qn,ze,ct,x1,y1,zk,zw]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,qh,ze,vre,vk,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,so,hz,qh,ze,vre,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    simp only [auxSpecE45,zero_mul,add_zero] at fy
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [lo,hc,hL,hX,eu,hi,iv,hK,b0,so,hz,re,reH,fy,alt]
    · linarith only [lo,hc,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,iv,b0,so,hz,re,reH,fy,alt,arg]
    · linarith only [lo,hc,hL,hX,eu,hi,ha,b0,so,hz,va,residual,reH,fy,alt,arg]
    · linarith only [lo,hc,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,hz,va,re,residual,reH,fy,alt,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    have nk : e+2*v ≤ K+i := by clear * - hr en eu hi vn iv hp hv3 so ke b0; by_cases vv : v=1 <;> omega
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,ge,mb,mt,ny]
      · linarith only [lo,hc,eu,iv,hs,b0,so,hz,ke,reV,me,mx,ge,mb,mt,ny]
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,mx,ge,mb,mt,nl,ny]
      · linarith only [lo,hc,eu,iv,hs,b0,so,hz,ke,reV,mx,ge,mb,mt,nl,ny]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,me,mx,mb,mt,ny]
      · linarith only [lo,hc,eu,iv,hs,b0,so,hz,ke,reV,me,mx,ge,mb,mt,ny]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,ke,reV,me,mx,ge,mb,ny]
      · linarith only [hc,hi,vn,b0,hz,re,ke,ww,ge,nl,nx,ny,nk]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,hs,b0,so,hz,ke,x0,reV,ge,gc,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,me,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,hz,ke,l0,x0,reV,ge,gc,mb,ny,mL]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,l0,x0,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,hz,va,ke,x0,reV,ge,gc,mb,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,b0,so,hz,ke,reV,me,mx,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hi,vn,b0,hz,re,ke,ww,mx,ge,gc,ny,nk,mL,mG]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,auxSpecE45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,eu,hs,b0,so,hz,va,qn,qh,geq,k2,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,eu,ha,hs,b0,so,hz,va,qn,qh,geq,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,eu,vn,ha,hs,b0,so,hz,qn,qh,geq,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,hX,eu,ha,hs,b0,so,hz,va,qn,qh,geq,k2,ge,ny]
      · linarith only [lo,hc,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,k2,ge,arg,ny]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc4 : 0 ≤ 3*r+e-a+i-5*v-136 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc5 : 0 ≤ 4*r+2*e-a+i-7*v-182 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,eu,vn,b0,hz,up,qn,geq,k4,ge,arg,ny,nx,mc4,mc5]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-3*v-86 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc4 : 0 ≤ 3*r+e-a+i-5*v-130 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hX,eu,hi,vn,b0,hz,up,qh,geq,k3,ge,arg,ny,nl,mc1,mc4]
      · linarith only [lo,hc,hL,hX,eu,b0,so,hz,va,qn,qh,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,ge,gc]
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      linarith only [lo,hL,hX,eu,hs,b0,so,hz,va,re,qn,qh,wr,geq,ny,gc,gc2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
