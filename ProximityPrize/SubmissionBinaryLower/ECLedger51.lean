import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

theorem Point39.pePriceECLow : ValidD50 32 0 (dSpec47 0) ⟨638,733,328,490,1262,67,67,18,0,0,1638,966,-830,2605,2⟩ 0 := by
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
    norm_num [ZeroED47,oneED47] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
    · linarith only [hc,vn,hs,b0,re,vrw,ct,l1,x1,y1]
    · linarith only [hc,hL,hX,vn,hr,hs,b0,re,vrw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,vn,hs,b0,re,vrw,ct,y1]
    · linarith only [lo,hc,hL,eu,hK,hs,b0,so,ze,vw,ct,x1,y1]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,ze,vre,vk,vw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,hK,hs,b0,so,ze,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src sv; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [hc,hL,hX,en,hr,hs,b0,so,va,ie,hG,dt,fy,cond]
      · linarith only [hc,hL,hX,en,hr,hs,b0,so,ie,hG,fy,alt,cond]
      · linarith only [hc,hL,hX,en,hr,hs,b0,so,va,ie,hG,dt,fy,alt]
      · linarith only [hc,hL,hX,en,hr,hs,b0,so,va,ie,hG,dt,fy,alt]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [hc,hL,hX,en,hr,hs,b0,so,ie,hG,fy,alt,arg]
    · linarith only [hc,hX,en,hi,hr,b0,so,ie,hG,fy,alt,arg,argL]
    · linarith only [hc,hL,hX,en,hr,hs,b0,so,ie,hG,residual,fy,alt]
    · linarith only [hc,hL,hX,en,vn,ha,b0,so,ie,hG,rG,fy,alt,arg]
    · linarith only [hc,hX,en,hs,b0,so,va,ie,rG,reH,fy,alt,arg,argL]
    · linarith only [hc,hL,hX,en,hi,b0,va,ie,hG,hw,residual,fy,alt,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src hv3; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [hc,en,hr,hs,b0,so,va,ie,ww,me,mx,ge,mb,mt,ny]
      · linarith only [hc,en,hs,b0,so,ie,ww,reV,me,mx,ge,mb,mt,ny]
      · linarith only [hc,en,hs,b0,so,va,ie,ww,reV,me,mx,ge,mb,nl,ny]
      · linarith only [hc,en,hr,b0,so,ie,ww,reV,mx,ge,mb,mt,nl,ny]
      · linarith only [hc,hL,en,hs,b0,so,va,ie,ww,reV,me,mx,mb,mt,ny]
      · linarith only [hc,en,hr,b0,so,ie,ww,reV,me,mx,ge,mb,mt,ny]
      · linarith only [hc,hL,en,hs,b0,so,va,ie,ww,reV,me,mx,ge,mb,ny]
      · linarith only [hc,en,hs,b0,so,ww,reV,ge,nl,nx,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hL,hX,en,hs,b0,so,va,ie,ww,reV,ge,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hr,hs,b0,so,va,ie,ww,l0,x0,me,ge,mb,ny]
      · linarith only [hc,hL,hX,en,hs,b0,so,ie,ww,me,ge,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hs,b0,so,ie,ww,reV,me,mx,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hL,hX,en,hs,b0,so,va,ie,ww,reV,ge,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [en,hr,hs,b0,so,va,ie,ww,l0,x0,me,ge,gc,mb,ny]
      · linarith only [hL,en,hs,b0,so,ie,ww,reV,me,mx,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [en,hs,b0,so,ie,ww,x0,reV,me,mx,ge,gc,mb,ny]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,dSpec47] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [hc,en,hs,b0,so,va,ie,geq,k1,ge,arg,ny,nl,nx]
      · linarith only [hc,hL,en,vn,ha,hs,b0,so,ie,geq,ge,arg,ny,nx]
      · linarith only [hc,hX,en,vn,ha,hs,b0,so,ie,geq,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-90 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hX,en,vn,ha,b0,so,up,ie,geq,ge,arg,ny,mc6]
      · linarith only [hc,en,vn,ha,hs,b0,so,ie,geq,ge,arg,ny,nl,nx]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r+e-a+i-b-4*v-46 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc5 : 0 ≤ 4*r+3*e-a+i-b-8*v-94 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,vn,b0,so,up,geq,ge,arg,ny,nx,mc1,mc5]
      · linarith only [hc,hX,en,b0,so,va,ie,geq,k1,k3,ge,arg,ny,nl]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
          have mc1 : 0 ≤ 2*r-a+i-2*v-43 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          have mc4 : 0 ≤ 3*r-e-a+3*i-2*v-65 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          linarith only [hc,hL,hX,en,vn,b0,up,ie,geq,ge,arg,ny,mc1,mc4]
        · linarith only [lo,hc,hL,hX,en,b0,so,va,ie,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [hL,hX,en,vn,ha,b0,so,ie,geq,k3,ny,ge,gc,arg]
      · linarith only [lo,hX,en,ha,hs,b0,so,va,ie,k2,ny,ge,gc,arg,nl]
      · linarith only [hL,hX,en,b0,so,va,ie,geq,k1,k3,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [hL,hX,en,vn,ha,b0,so,ie,geq,k3,ny,ge,gc,arg]
      · linarith only [hL,hX,en,vn,ha,b0,so,ie,geq,k3,ny,ge,gc,arg]
      · linarith only [lo,en,ha,hs,b0,so,va,ie,k2,ny,ge,gc,arg,nl,nx]
      · linarith only [hL,hX,en,b0,so,va,ie,geq,k1,k3,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      linarith only [lo,hL,hX,en,ha,hs,b0,so,va,ie,geq,k2,ny,gc,gc2]

theorem Point39.pePriceECHigh : ValidD50 32 0 (dSpec47 0) ⟨302,359,185,182,652,23,11,18,0,0,790,831,-32,0,1⟩ 0 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    norm_num [ZeroED47,oneED47] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,vn,hs,b0,re,vrw,ct,l1,x1,y1]
    · linarith only [hc,hL,hX,hi,vn,hr,hs,b0,re,vrw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,hi,vn,hs,b0,re,vrw,ct,y1]
    · linarith only [lo,hc,hL,eu,hi,hs,b0,so,vrw,vw,ct,x1,y1]
    · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,so,vrw,vw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,hi,hK,hs,b0,so,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [lo,hc,hL,hX,eu,hi,b0,so,va,re,residual,reH,dt,fy,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,iv,b0,so,re,reH,fy,alt,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,b0,so,va,re,residual,reH,fy,alt,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,b0,so,va,re,residual,reH,fy,alt,cond]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [lo,hc,hL,hX,eu,hi,iv,b0,so,re,reH,fy,alt,arg]
    · linarith only [lo,hc,hX,eu,hi,iv,b0,so,re,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,iv,b0,so,re,residual,reH,fy,alt]
    · linarith only [lo,hc,hL,hX,eu,hi,b0,so,va,re,residual,reH,fy,alt,arg]
    · linarith only [lo,hc,hX,eu,hi,b0,so,va,re,residual,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,iv,b0,va,hw,residual,reH,fy,alt,arg]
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
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [lo,hc,eu,hi,hs,b0,so,va,ww,reV,me,mx,ge,mb,mt,ny]
      · have nex : 3*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,b0,so,ww,reV,me,mx,mb,mt,ny,nex]
      · linarith only [lo,hc,eu,hi,hs,b0,so,va,ww,reV,mx,ge,mb,mt,nl,ny]
      · have nex : 2*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,b0,so,ww,reV,mx,mb,mt,nl,ny,nex]
      · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,so,va,ww,reV,mx,mb,mt,ny]
      · have nex : 1*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,b0,so,ww,reV,me,mx,mb,mt,ny,nex]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,va,ww,reV,me,mx,ge,mb,ny]
      · linarith only [hc,hi,vn,b0,re,ke,ww,ge,nl,nx,ny,nk]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,so,va,ww,x0,reV,ge,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,ww,x0,reV,mx,ge,gc,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,b0,so,ww,x0,reV,me,mx,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,ww,x0,reV,mx,ge,gc,mb,ny,mL]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,so,va,ww,reV,ge,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,ww,x0,reV,mx,ge,gc,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,b0,so,ww,l0,reV,me,mx,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,b0,so,ww,x0,reV,mx,ge,gc,mb,ny,mL]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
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
      simp only [Main,dSpec47] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,eu,hi,hs,b0,so,va,geq,k2,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,va,geq,k2,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,eu,vn,ha,hs,b0,so,geq,k4,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-90 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hX,eu,vn,ha,b0,so,up,geq,k4,ge,arg,ny,mc6]
      · linarith only [lo,hc,eu,vn,ha,hs,b0,so,geq,k4,ge,arg,ny,nl,nx]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-72 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,eu,vn,ha,b0,so,up,geq,k4,ge,arg,ny,nx,mc6]
      · linarith only [lo,hc,hX,eu,hi,b0,so,va,geq,k1,k2,ge,arg,ny,nl]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
          have mc1 : 0 ≤ 2*r-a+i-2*v-43 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          have mc5 : 0 ≤ 4*r-2*e-a+5*i-2*v-87 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          linarith only [hc,hL,hX,eu,b0,up,geq,k1,k2,k3,ge,arg,ny,mc1,mc5]
        · linarith only [lo,hc,hL,hX,eu,hi,b0,so,va,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,hX,eu,hi,b0,so,va,geq,k2,k4,ny,ge,gc,arg]
      · linarith only [lo,hX,eu,hi,b0,so,va,geq,k2,k4,ny,ge,gc,arg,nl]
      · linarith only [lo,hL,hX,eu,hi,b0,geq,k1,k2,k3,k4,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,hX,eu,hi,b0,so,va,geq,k2,k4,ny,ge,gc,arg]
      · linarith only [lo,hL,hX,eu,hi,b0,so,va,geq,k2,k4,ny,ge,gc,arg]
      · linarith only [lo,eu,hi,b0,so,va,re,geq,k2,ny,ge,gc,arg,nl,nx]
      · linarith only [lo,hL,hX,eu,hi,b0,so,va,geq,k1,k2,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      linarith only [lo,hL,hX,eu,hi,b0,so,va,re,geq,k1,k2,ny,ge,gc]

theorem Point39.pePriceECA : ValidE50 32 auxSpecE45 ⟨20,20,4,19,22,13,1,0,0,6,63,40,0,14,1⟩ 0 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have ze : e+i+v ≤ 1 := by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    simp only [Zero,auxSpecE45] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hs,hz,vre,vrw,vk,vw,ct,l1,y1]
    · linarith only [hc,hs,vre,vrw,vk,vw,ct,l1,z1,y1]
    · linarith only [hc,hL,en,hi,hr,hz,vre,vrw,ct,y1]
    · linarith only [hc,hL,en,hi,hr,hs,vrw,vw,ct,z1,y1]
    · linarith only [hc,hL,en,hi,hr,hz,vre,vrw,vw,ct,y1]
    · have zk : e+2*v ≤ K+i := by
        clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
        by_cases iz : i=1 <;> by_cases vv : v=1 <;> by_cases neg : w<0 <;> omega
      linarith only [hc,hL,hK,hz,vk,vw,ct,y1,zk]
    · linarith only [lo,hc,hL,eu,hs,vre,vrw,vk,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,eu,hs,b0,so,hz,ze,vrw,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src sv; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    simp only [auxSpecE45,zero_mul,add_zero] at fy
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [lo,hc,hL,hi,iv,hK,b0,so,hz,re,ie,reH,fy,alt]
    · linarith only [lo,hc,hi,iv,b0,so,hz,re,ie,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hi,iv,b0,so,hz,re,ie,reH,fy,alt,arg]
    · linarith only [lo,hc,hL,eu,hi,b0,so,hz,va,re,hG,reH,fy,alt,arg]
    · linarith only [lo,hc,eu,hi,b0,so,hz,va,re,hG,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hi,iv,b0,so,hz,va,ie,hG,residual,fy,alt,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src hv3; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,me,ge,mb,mt,ny]
      · linarith only [lo,hc,hi,iv,b0,so,hz,ie,ke,reV,me,ge,mb,mt,ny]
      · linarith only [lo,hc,eu,hi,hs,b0,so,hz,va,ww,reV,ge,mb,mt,nl,ny]
      · have nex : 2*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,hi,iv,b0,so,hz,ke,reV,ge,mb,mt,nl,ny,nex]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,ww,reV,me,mb,mt,ny]
      · have nex : 1*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,hi,iv,b0,so,hz,ke,reV,me,ge,mb,mt,ny,nex]
      · linarith only [hc,hL,en,hi,hs,b0,so,hz,va,ke,reV,me,ge,mb,ny]
      · linarith only [hc,en,hi,hs,b0,so,hz,ke,reV,ge,nl,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hi,hs,b0,so,hz,va,ww,l0,reV,me,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hi,hs,b0,so,hz,va,ww,l0,reV,me,ge,gc,mb,ny]
      · linarith only [hc,hi,b0,so,hz,ie,ke,l0,reV,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hs,b0,so,hz,ke,reV,me,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hL,hi,hs,b0,so,hz,va,ww,reV,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hL,hi,hs,b0,so,hz,va,ww,reV,me,ge,gc,mb,ny]
      · linarith only [hi,b0,so,hz,ie,ke,l0,reV,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [en,hi,hs,b0,so,hz,ke,reV,me,ge,gc,mb,ny]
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
      · linarith only [lo,hc,eu,b0,so,hz,va,wr,geq,k1,k2,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,eu,hi,hs,b0,so,hz,va,geq,k2,ge,arg,ny]
      · linarith only [lo,hc,eu,hi,b0,so,hz,va,geq,k2,k4,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,eu,hi,b0,so,hz,va,wr,geq,k1,k2,arg,ny]
      · linarith only [lo,hc,hL,eu,b0,so,hz,va,re,wr,geq,k1,k2,ge,ny]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-72 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,eu,vn,b0,so,hz,up,geq,k4,ge,arg,ny,mc6]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-2*v-43 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc4 : 0 ≤ 3*r-e-a+3*i-2*v-65 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hz,up,ie,geq,k1,k3,ge,arg,ny,nl,mc1,mc4]
      · linarith only [lo,hc,hL,eu,hi,b0,so,hz,va,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [hc,hL,eu,b0,so,hz,va,re,up,wr,k1,k2,ny,ge,gc]
      · linarith only [lo,hc,eu,hi,b0,so,hz,va,wr,k1,k2,ny,gc,arg,nl]
      · linarith only [lo,hc,hL,eu,hi,b0,so,hz,va,wr,k1,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [hc,hL,hi,b0,so,hz,va,re,up,wr,k1,k2,ny,ge,gc]
      · linarith only [hc,hL,hi,b0,so,hz,va,re,up,wr,k1,k2,ny,ge,gc]
      · linarith only [hc,hi,b0,so,hz,va,re,up,wr,k1,k2,ny,ge,gc,nl]
      · linarith only [hc,hL,hi,b0,so,hz,va,re,up,wr,k1,k2,ny,ge,gc]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      linarith only [hc,hL,eu,b0,so,hz,va,re,up,wr,k1,k2,ny,gc,gc2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
