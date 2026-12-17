import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

theorem Point39.pePay52d2_64_64C : ValidD50 64 2 (dSpec47 2) ⟨221,285,178,115,487,41,1,9,0,0,580,574,0,578,1⟩ 3 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have q52:=qh.2 (by decide)
    obtain ⟨qh,_⟩:=qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ze : e+i+v ≤ 1 := by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    norm_num [ZeroED47,oneED47] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,vn,hs,re,qn,vrw,ct,l1,x1,y1]
    · by_cases gain : 0<8*K-4*w-34-31*i
      · have pay:=q52 gain
        linarith only [lo,hc,hL,hX,vn,iv,hr,re,vrw,ct,y1,pay]
      · linarith only [lo,hc,hL,hX,vn,iv,hr,qh,ze,vrw,ct,y1,gain]
    · linarith only [lo,hc,hL,hX,eu,hi,vn,hs,re,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,eu,hs,qh,ze,vre,vk,vw,ct,x1,y1]
    · linarith only [lo,hc,hL,hX,eu,hs,b0,so,qh,vre,vk,vw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,hK,hs,b0,so,qn,ze,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src sv; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [hc,hL,hX,en,hi,hr,b0,so,va,hG,dt,fy,alt,cond]
      · linarith only [hc,hL,hX,en,hi,hr,b0,so,ie,hG,fy,alt,cond]
      · linarith only [hc,hL,hX,en,hi,hr,hs,b0,so,va,hG,dt,fy,alt]
      · linarith only [hc,hL,hX,en,hi,hr,hs,b0,so,va,hG,dt,fy,alt]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [hc,hL,hX,en,hi,hr,b0,so,ie,hG,fy,alt,arg]
    · linarith only [hc,hX,en,hi,hr,b0,so,ie,hG,fy,alt,arg,argL]
    · linarith only [hc,hL,hX,en,hi,hr,b0,so,ie,hG,residual,fy,alt]
    · linarith only [hc,hL,hX,en,hi,hr,hs,b0,so,va,hG,fy,alt,arg]
    · linarith only [hc,hX,en,hi,hs,b0,va,hG,residual,reH,fy,alt,arg,argL]
    · linarith only [hc,hL,hX,en,hi,b0,va,ie,hG,residual,rG,fy,alt,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [hc,en,hi,hr,hs,b0,so,va,ww,me,mx,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hs,b0,so,ww,reV,me,mx,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hs,b0,so,va,ww,reV,me,mx,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,b0,so,ww,reV,me,mx,ge,mb,mt,ny]
      · linarith only [hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,ge,mb,mt,ny]
      · linarith only [hc,hL,hX,en,hi,hr,b0,so,ww,reV,mx,mb,mt,ny]
      · linarith only [hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,mx,ge,mb,ny]
      · linarith only [hc,en,hi,hs,b0,so,ww,reV,ge,nl,nx,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hL,hX,en,hi,hr,hs,b0,so,va,ww,ge,gc,mb,ny]
      · linarith only [hc,hL,hX,en,hs,b0,so,ww,reV,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hs,b0,so,ww,x0,reV,me,mx,ge,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,hL,hX,en,hi,hs,b0,so,va,ww,reV,ge,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hL,hX,en,hi,hr,b0,so,va,ww,reV,ge,mb,ny,mG]
      · linarith only [hc,hL,hX,en,hi,hs,b0,so,ww,reV,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hs,b0,so,ww,l0,x0,reV,ge,gc,mb,ny]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,dSpec47] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,en,hs,b0,so,va,ie,qh,geq,k1,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,en,hs,b0,so,va,ie,qh,geq,k1,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,en,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,hX,en,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-2*v-103 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc4 : 0 ≤ 3*r-e-a+3*i-2*v-155 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,en,vn,b0,so,up,ie,qn,geq,ge,arg,ny,nl,nx,mc1,mc4]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-3*v-90 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc4 : 0 ≤ 3*r+e-a+i-5*v-136 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hi,vn,b0,up,qn,geq,k4,ge,arg,ny,nx,mc1,mc4]
      · linarith only [lo,hc,hX,en,hi,b0,so,va,qh,geq,k1,k2,ge,arg,ny,nl]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
          have mc1 : 0 ≤ 2*r-a+i-3*v-86 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          have mc4 : 0 ≤ 3*r+e-a+i-5*v-130 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          linarith only [hc,hL,hX,en,hi,vn,up,qh,geq,k3,ge,arg,ny,mc1,mc4]
        · linarith only [lo,hc,hL,hX,en,hi,b0,so,va,qh,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,hX,en,hs,b0,so,va,ie,qn,qh,k2,ny,ge,gc,arg]
      · linarith only [lo,hX,en,ha,hs,b0,so,va,qn,qh,k2,ny,ge,gc,arg,nl]
      · linarith only [lo,hL,hX,en,hs,b0,so,va,ie,qn,qh,geq,k2,ny,ge,gc]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,hX,en,ha,hs,b0,so,va,qn,qh,k2,ny,ge,gc,arg]
      · linarith only [lo,hL,hX,en,ha,b0,so,va,qn,qh,geq,k2,ny,ge,gc,arg]
      · linarith only [en,hi,ha,b0,so,va,qn,k3,ny,ge,gc,arg,nl,nx]
      · linarith only [lo,hL,hX,en,b0,so,va,qn,qh,geq,k1,k2,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      linarith only [lo,hL,hX,en,hs,b0,so,va,ie,qn,qh,geq,k2,ny,gc,gc2]

theorem Point39.pePay52d2_64_64L : ValidD50 64 2 (dSpec47 2) ⟨181,269,139,118,353,24,4,6,0,0,259,622,0,0,1⟩ 6 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have q52:=qh.2 (by decide)
    obtain ⟨qh,_⟩:=qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ze : e+i+v ≤ 1 := by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    norm_num [ZeroED47,oneED47] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,vn,hs,re,qn,vrw,ct,l1,x1,y1]
    · by_cases gain : 0<8*K-4*w-34-31*i
      · have pay:=q52 gain
        linarith only [lo,hc,hL,hX,en,vn,iv,hr,vrw,ct,y1,pay]
      · linarith only [lo,hc,hL,hX,en,vn,iv,hr,qh,vrw,ct,y1,gain]
    · linarith only [lo,hc,hL,hX,en,hi,vn,hr,hs,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,eu,hs,qn,qh,ze,vre,vw,ct,x1,y1]
    · linarith only [lo,hc,hL,hX,eu,hs,re,qn,qh,vre,vw,ct,y1]
    · linarith only [lo,hc,hL,hX,eu,hi,hK,b0,so,qn,qh,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,va,re,residual,reH,fy,alt,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,fy,alt,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,ha,hs,b0,so,residual,reH,dt,fy,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,dt,fy,cond]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,dt,fy,alt]
    · linarith only [lo,hc,hX,eu,hi,hs,b0,re,residual,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,hs,b0,re,residual,reH,fy,alt,arg]
    · linarith only [lo,hc,hL,hX,eu,hi,vn,ha,hs,b0,residual,reH,fy,alt,arg]
    · linarith only [lo,hc,hX,eu,hi,vn,hs,b0,residual,rG,reH,fy,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,vn,hs,b0,residual,rG,reH,fy,arg]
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
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [lo,hc,eu,hi,ha,hs,va,ww,reV,me,mx,ge,mb,mt,ny]
      · have nex : 3*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,b0,so,ww,reV,me,mx,mb,mt,ny,nex]
      · linarith only [lo,hc,eu,hi,hs,va,re,ww,reV,mx,ge,mb,mt,nl,ny]
      · have nex : 2*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,b0,so,ww,reV,mx,mb,mt,nl,ny,nex]
      · linarith only [lo,hc,hL,hX,eu,hi,hs,va,re,ww,reV,ge,mb,mt,ny]
      · linarith only [lo,hc,hL,eu,hi,hs,re,ww,reV,me,mx,mb,mt,ny]
      · linarith only [lo,hc,hL,eu,hi,ha,hs,re,ww,reV,me,mx,ge,mb,ny]
      · linarith only [hc,hi,vn,b0,so,re,ww,ge,nl,nx,ny,nk]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,hL,hX,eu,hi,ha,hs,va,ww,reV,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,hs,re,ww,x0,reV,ge,gc,ny,mL,mG]
      · linarith only [lo,hc,eu,hi,hs,ww,x0,reV,me,mx,ge,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,hs,re,ww,x0,reV,me,mx,ge,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,hL,hX,eu,hi,ha,hs,va,re,ww,ge,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,re,ww,l0,x0,reV,ge,gc,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,re,ww,l0,x0,reV,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,hs,re,ww,l0,x0,reV,me,ge,gc,mb,ny]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,dSpec47] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,eu,ha,hs,b0,so,va,qn,qh,geq,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,eu,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,eu,vn,ha,b0,so,qn,qh,geq,k4,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,hX,eu,vn,hs,b0,so,qn,qh,geq,k4,ge,arg,ny]
      · linarith only [lo,hc,eu,vn,hs,b0,so,qn,qh,geq,k4,ge,arg,ny,nl,nx]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-3*v-90 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,eu,hi,vn,b0,so,up,qn,geq,k4,ge,arg,ny,nx,mc1]
      · linarith only [lo,hc,hX,eu,ha,b0,so,va,qn,qh,geq,k2,ge,arg,ny,nl]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
          have mc1 : 0 ≤ 2*r-a+i-3*v-86 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          have mc5 : 0 ≤ 4*r+2*e-a+i-7*v-174 := by
            clear * - choices up lo so wr geq k1 k2 hp ha ge arg
            rcases choices with a0|a0|a0|a0|a0 <;> omega
          linarith only [hc,hL,hX,eu,hi,vn,up,qh,geq,k3,ge,arg,ny,mc1,mc5]
        · linarith only [lo,hc,hL,hX,eu,b0,so,va,qn,qh,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg]
      · linarith only [lo,hX,eu,vn,ha,b0,qn,qh,geq,k2,k4,ny,ge,gc,arg,nl]
      · linarith only [lo,hL,hX,eu,ha,b0,so,va,qn,qh,geq,k2,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,k2,ny,ge,gc,arg]
      · linarith only [lo,hL,hX,eu,vn,ha,b0,qn,qh,geq,k2,k4,ny,ge,gc,arg]
      · linarith only [lo,eu,hi,vn,ha,b0,qn,geq,k2,k3,k4,ny,gc,arg,nl,nx]
      · linarith only [lo,hL,hX,eu,ha,hs,b0,so,qn,qh,geq,k2,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      linarith only [lo,hL,hX,eu,vn,ha,hs,b0,so,qn,qh,geq,k2,ny,gc,gc2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
