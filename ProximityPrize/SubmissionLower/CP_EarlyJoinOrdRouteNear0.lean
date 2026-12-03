import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockRows0_c77cf7ce9225d969
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
set_option Elab.async false

-- merge9 module CP_Batch_EarlyJoinOrdSources2_9f4843440b3856dd
section Merged_CP_Batch_EarlyJoinOrdSources2_9f4843440b3856dd

/- Transported from Checkpoint.EarlyJoinOrdSources2. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row48 : Request :=
  ⟨⟨⟨2600,3628,793,45124⟩,532875289296896,4792991160379⟩,15,2,1,302619,25⟩

private theorem fits_row48 : TerminalWitness.Fits req_row48 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row48.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row48.shape.m-2*req_row48.shape.J) req_row48.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row48.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row48.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row48 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row48, fits_row48, [2336, 2345, 2370, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row49 : Request :=
  ⟨⟨⟨2800,3907,854,130242⟩,665461916958720,6445344460182⟩,22,3,1,385979,10⟩

private theorem fits_row49 : TerminalWitness.Fits req_row49 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row49.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row49.shape.m-2*req_row49.shape.J) req_row49.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row49.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row49.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row49 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row49, fits_row49, [2335, 2341, 2358, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row50 : Request :=
  ⟨⟨⟨2600,3628,793,115771⟩,532875289296896,4792991160379⟩,22,3,1,385979,13⟩

private theorem fits_row50 : TerminalWitness.Fits req_row50 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row50.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row50.shape.m-2*req_row50.shape.J) req_row50.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row50.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row50.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row50 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row50, fits_row50, [2338, 2352, 2391, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row51 : Request :=
  ⟨⟨⟨2600,3628,793,102908⟩,532875289296896,4792991160379⟩,22,3,1,385979,15⟩

private theorem fits_row51 : TerminalWitness.Fits req_row51 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row51.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row51.shape.m-2*req_row51.shape.J) req_row51.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row51.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row51.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row51 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row51, fits_row51, [2342, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row52 : Request :=
  ⟨⟨⟨2600,3628,793,81311⟩,532875289296896,4792991160379⟩,22,3,1,385979,17⟩

private theorem fits_row52 : TerminalWitness.Fits req_row52 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row52.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row52.shape.m-2*req_row52.shape.J) req_row52.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row52.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row52.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row52 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row52, fits_row52, [2335, 2341, 2357, 2402, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row53 : Request :=
  ⟨⟨⟨2800,3907,854,72277⟩,665461916958720,6445344460182⟩,22,3,1,385979,18⟩

private theorem fits_row53 : TerminalWitness.Fits req_row53 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row53.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row53.shape.m-2*req_row53.shape.J) req_row53.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row53.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row53.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row53 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row53, fits_row53, [2338, 2352, 2391, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row54 : Request :=
  ⟨⟨⟨2600,3628,793,57109⟩,532875289296896,4792991160379⟩,22,3,1,385979,21⟩

private theorem fits_row54 : TerminalWitness.Fits req_row54 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row54.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row54.shape.m-2*req_row54.shape.J) req_row54.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row54.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row54.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row54 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row54, fits_row54, [2342, 2368, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row55 : Request :=
  ⟨⟨⟨2800,3906,854,64247⟩,665461916958720,6440035562832⟩,32,3,1,385979,24⟩

private theorem fits_row55 : TerminalWitness.Fits req_row55 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row55.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row55.shape.m-2*req_row55.shape.J) req_row55.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row55.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row55.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row55 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row55, fits_row55, [2344, 2375, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row56 : Request :=
  ⟨⟨⟨2800,3906,854,40111⟩,665461916958720,6440035562832⟩,32,3,1,385979,27⟩

private theorem fits_row56 : TerminalWitness.Fits req_row56 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row56.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row56.shape.m-2*req_row56.shape.J) req_row56.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row56.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row56.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row56 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row56, fits_row56, [2341, 2363, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row57 : Request :=
  ⟨⟨⟨2800,3906,854,35655⟩,665461916958720,6440035562832⟩,45,3,1,385979,32⟩

private theorem fits_row57 : TerminalWitness.Fits req_row57 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row57.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row57.shape.m-2*req_row57.shape.J) req_row57.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row57.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row57.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row57 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row57, fits_row57, [2339, 2356, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row58 : Request :=
  ⟨⟨⟨2300,3208,724,28173⟩,377903408742400,3004743122568⟩,45,3,1,385979,36⟩

private theorem fits_row58 : TerminalWitness.Fits req_row58 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row58.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row58.shape.m-2*req_row58.shape.J) req_row58.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row58.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row58.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row58 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row58, fits_row58, [2343, 2371, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row59 : Request :=
  ⟨⟨⟨2600,3626,793,28173⟩,532875289296896,4784491173220⟩,63,3,1,385979,42⟩

private theorem fits_row59 : TerminalWitness.Fits req_row59 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row59.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row59.shape.m-2*req_row59.shape.J) req_row59.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row59.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row59.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row59 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row59, fits_row59, [2344, 2375, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row60 : Request :=
  ⟨⟨⟨2800,3905,854,31694⟩,665461916958720,6434729640882⟩,85,3,1,385979,48⟩

private theorem fits_row60 : TerminalWitness.Fits req_row60 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row60.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row60.shape.m-2*req_row60.shape.J) req_row60.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row60.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row60.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row60 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row60, fits_row60, [2340, 2360, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row61 : Request :=
  ⟨⟨⟨2000,2788,630,28173⟩,248682526801920,1716449496361⟩,85,3,1,385979,65⟩

private theorem fits_row61 : TerminalWitness.Fits req_row61 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row61.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row61.shape.m-2*req_row61.shape.J) req_row61.shape.J = 6*248682526801920 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row61.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row61.shape = 248682526801920
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row61 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row61, fits_row61, [2342, 2368, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row62 : Request :=
  ⟨⟨⟨2800,3903,854,31694⟩,665461916958720,6424126719762⟩,115,3,1,385979,65⟩

private theorem fits_row62 : TerminalWitness.Fits req_row62 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row62.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row62.shape.m-2*req_row62.shape.J) req_row62.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row62.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row62.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row62 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row62, fits_row62, [2348, 2391, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row63 : Request :=
  ⟨⟨⟨2000,2787,630,31694⟩,248682526801920,1714466862180⟩,115,3,1,385979,97⟩

private theorem fits_row63 : TerminalWitness.Fits req_row63 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row63.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row63.shape.m-2*req_row63.shape.J) req_row63.shape.J = 6*248682526801920 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row63.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row63.shape = 248682526801920
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row63 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row63, fits_row63, [2336, 2344, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row64 : Request :=
  ⟨⟨⟨2600,3623,819,35655⟩,546063062138880,4892906717079⟩,150,3,1,385979,97⟩

private theorem fits_row64 : TerminalWitness.Fits req_row64 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row64.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row64.shape.m-2*req_row64.shape.J) req_row64.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row64.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row64.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row64 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row64, fits_row64, [2342, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row65 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,3,1,385979,161⟩

private theorem fits_row65 : TerminalWitness.Fits req_row65 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row65.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row65.shape.m-2*req_row65.shape.J) req_row65.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row65.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row65.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row65 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row65, fits_row65, [2357, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row66 : Request :=
  ⟨⟨⟨2300,3203,702,50764⟩,369170633195520,2918855628076⟩,195,3,1,385979,257⟩

private theorem fits_row66 : TerminalWitness.Fits req_row66 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row66.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row66.shape.m-2*req_row66.shape.J) req_row66.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row66.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row66.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row66 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row66, fits_row66, [2343, 2372, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row67 : Request :=
  ⟨⟨⟨3000,4178,894,64247⟩,804053213511680,8288484232853⟩,250,3,1,385979,257⟩

private theorem fits_row67 : TerminalWitness.Fits req_row67 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row67.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row67.shape.m-2*req_row67.shape.J) req_row67.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row67.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row67.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row67 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row67, fits_row67, [2347, 2387, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row68 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,3,1,385979,513⟩

private theorem fits_row68 : TerminalWitness.Fits req_row68 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row68.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row68.shape.m-2*req_row68.shape.J) req_row68.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row68.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row68.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row68 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row68, fits_row68, [2344, 2376, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row69 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,3,1,385979,1025⟩

private theorem fits_row69 : TerminalWitness.Fits req_row69 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row69.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row69.shape.m-2*req_row69.shape.J) req_row69.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row69.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row69.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row69 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row69, fits_row69, [2342, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row70 : Request :=
  ⟨⟨⟨3000,4175,894,127905⟩,804053213511680,8269353083383⟩,325,3,1,385979,1025⟩

private theorem fits_row70 : TerminalWitness.Fits req_row70 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row70.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row70.shape.m-2*req_row70.shape.J) req_row70.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row70.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row70.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row70 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row70, fits_row70, [2339, 2356, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row71 : Request :=
  ⟨⟨⟨1750,2435,522,70068⟩,159899889172480,959076692411⟩,195,3,1,385979,2049⟩

private theorem fits_row71 : TerminalWitness.Fits req_row71 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row71.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row71.shape.m-2*req_row71.shape.J) req_row71.shape.J = 6*159899889172480 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row71.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row71.shape = 159899889172480
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row71 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row71, fits_row71, [2349, 2396, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdSources3. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row72 : Request :=
  ⟨⟨⟨2800,3896,812,157727⟩,640331821875200,6140432144913⟩,325,3,1,385979,4097⟩

private theorem fits_row72 : TerminalWitness.Fits req_row72 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row72.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row72.shape.m-2*req_row72.shape.J) req_row72.shape.J = 6*640331821875200 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row72.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row72.shape = 640331821875200
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row72 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row72, fits_row72, [2339, 2356, 2406, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row73 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,3,1,385979,8193⟩

private theorem fits_row73 : TerminalWitness.Fits req_row73 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row73.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row73.shape.m-2*req_row73.shape.J) req_row73.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row73.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row73.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row73 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row73, fits_row73, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row74 : Request :=
  ⟨⟨⟨2000,2782,596,194349⟩,238428431581184,1632591172707⟩,250,3,1,385979,16385⟩

private theorem fits_row74 : TerminalWitness.Fits req_row74 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row74.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row74.shape.m-2*req_row74.shape.J) req_row74.shape.J = 6*238428431581184 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row74.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row74.shape = 238428431581184
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row74 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row74, fits_row74, [2340, 2360, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row75 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,3,1,385979,32769⟩

private theorem fits_row75 : TerminalWitness.Fits req_row75 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row75.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row75.shape.m-2*req_row75.shape.J) req_row75.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row75.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row75.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row75 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row75, fits_row75, [2337, 2348, 2381, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row76 : Request :=
  ⟨⟨⟨2800,3906,854,130242⟩,665461916958720,6440035562832⟩,45,4,1,514639,1⟩

private theorem fits_row76 : TerminalWitness.Fits req_row76 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row76.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row76.shape.m-2*req_row76.shape.J) req_row76.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row76.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row76.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row76 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row76, fits_row76, [2338, 2352, 2391, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row77 : Request :=
  ⟨⟨⟨2300,3209,702,91474⟩,369170633195520,2936492475204⟩,32,4,1,514639,3⟩

private theorem fits_row77 : TerminalWitness.Fits req_row77 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row77.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row77.shape.m-2*req_row77.shape.J) req_row77.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row77.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row77.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row77 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row77, fits_row77, [2343, 2371, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row78 : Request :=
  ⟨⟨⟨2300,3209,702,81311⟩,369170633195520,2936492475204⟩,32,4,1,514639,6⟩

private theorem fits_row78 : TerminalWitness.Fits req_row78 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row78.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row78.shape.m-2*req_row78.shape.J) req_row78.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row78.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row78.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row78 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row78, fits_row78, [2341, 2364, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row79 : Request :=
  ⟨⟨⟨2800,3906,854,91474⟩,665461916958720,6440035562832⟩,45,4,1,514639,10⟩

private theorem fits_row79 : TerminalWitness.Fits req_row79 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row79.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row79.shape.m-2*req_row79.shape.J) req_row79.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row79.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row79.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row79 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row79, fits_row79, [2336, 2344, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row80 : Request :=
  ⟨⟨⟨2800,3906,854,72277⟩,665461916958720,6440035562832⟩,45,4,1,514639,15⟩

private theorem fits_row80 : TerminalWitness.Fits req_row80 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row80.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row80.shape.m-2*req_row80.shape.J) req_row80.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row80.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row80.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row80 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row80, fits_row80, [2337, 2348, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row81 : Request :=
  ⟨⟨⟨2800,3906,854,50764⟩,665461916958720,6440035562832⟩,45,4,1,514639,21⟩

private theorem fits_row81 : TerminalWitness.Fits req_row81 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row81.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row81.shape.m-2*req_row81.shape.J) req_row81.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row81.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row81.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row81 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row81, fits_row81, [2336, 2345, 2370, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row82 : Request :=
  ⟨⟨⟨2600,3627,793,35655⟩,532875289296896,4788739883894⟩,45,4,1,514639,27⟩

private theorem fits_row82 : TerminalWitness.Fits req_row82 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row82.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row82.shape.m-2*req_row82.shape.J) req_row82.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row82.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row82.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row82 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row82, fits_row82, [2337, 2348, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row83 : Request :=
  ⟨⟨⟨2600,3626,793,31694⟩,532875289296896,4784491173220⟩,63,4,1,514639,36⟩

private theorem fits_row83 : TerminalWitness.Fits req_row83 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row83.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row83.shape.m-2*req_row83.shape.J) req_row83.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row83.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row83.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row83 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row83, fits_row83, [2336, 2344, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row84 : Request :=
  ⟨⟨⟨2600,3625,819,28173⟩,546063062138880,4901614794409⟩,85,4,1,514639,48⟩

private theorem fits_row84 : TerminalWitness.Fits req_row84 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row84.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row84.shape.m-2*req_row84.shape.J) req_row84.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row84.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row84.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row84 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row84, fits_row84, [2345, 2378, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row85 : Request :=
  ⟨⟨⟨2600,3624,819,31694⟩,546063062138880,4897259437389⟩,115,4,1,514639,65⟩

private theorem fits_row85 : TerminalWitness.Fits req_row85 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row85.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row85.shape.m-2*req_row85.shape.J) req_row85.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row85.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row85.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row85 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row85, fits_row85, [2352, 2406, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row86 : Request :=
  ⟨⟨⟨2000,2787,610,31694⟩,242679148707840,1672034111214⟩,115,4,1,514639,97⟩

private theorem fits_row86 : TerminalWitness.Fits req_row86 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row86.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row86.shape.m-2*req_row86.shape.J) req_row86.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row86.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row86.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row86 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row86, fits_row86, [2343, 2371, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row87 : Request :=
  ⟨⟨⟨2600,3623,793,35655⟩,532875289296896,4771760428124⟩,150,4,1,514639,97⟩

private theorem fits_row87 : TerminalWitness.Fits req_row87 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row87.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row87.shape.m-2*req_row87.shape.J) req_row87.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row87.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row87.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row87 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row87, fits_row87, [2342, 2368, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row88 : Request :=
  ⟨⟨⟨2600,3621,819,45081⟩,546063062138880,4884209183309⟩,195,4,1,514639,161⟩

private theorem fits_row88 : TerminalWitness.Fits req_row88 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row88.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row88.shape.m-2*req_row88.shape.J) req_row88.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row88.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row88.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row88 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row88, fits_row88, [2337, 2349, 2382, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row89 : Request :=
  ⟨⟨⟨2800,3901,834,40072⟩,653560508579840,6296101689637⟩,195,4,1,514639,161⟩

private theorem fits_row89 : TerminalWitness.Fits req_row89 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row89.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row89.shape.m-2*req_row89.shape.J) req_row89.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row89.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row89.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row89 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row89, fits_row89, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row90 : Request :=
  ⟨⟨⟨2300,3203,702,45124⟩,369170633195520,2918855628076⟩,195,4,1,514639,257⟩

private theorem fits_row90 : TerminalWitness.Fits req_row90 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row90.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row90.shape.m-2*req_row90.shape.J) req_row90.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row90.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row90.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row90 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row90, fits_row90, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row91 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,4,1,514639,257⟩

private theorem fits_row91 : TerminalWitness.Fits req_row91 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row91.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row91.shape.m-2*req_row91.shape.J) req_row91.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row91.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row91.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row91 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row91, fits_row91, [2339, 2357, 2408, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row92 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,4,1,514639,513⟩

private theorem fits_row92 : TerminalWitness.Fits req_row92 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row92.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row92.shape.m-2*req_row92.shape.J) req_row92.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row92.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row92.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row92 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row92, fits_row92, [2344, 2375, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row93 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,4,1,514639,513⟩

private theorem fits_row93 : TerminalWitness.Fits req_row93 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row93.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row93.shape.m-2*req_row93.shape.J) req_row93.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row93.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row93.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row93 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row93, fits_row93, [2347, 2387, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row94 : Request :=
  ⟨⟨⟨1450,2018,432,49853⟩,90926432911360,452250342305⟩,150,4,1,514639,1025⟩

private theorem fits_row94 : TerminalWitness.Fits req_row94 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row94.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row94.shape.m-2*req_row94.shape.J) req_row94.shape.J = 6*90926432911360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row94.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row94.shape = 90926432911360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row94 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row94, fits_row94, [2351, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row95 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,4,1,514639,1025⟩

private theorem fits_row95 : TerminalWitness.Fits req_row95 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row95.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row95.shape.m-2*req_row95.shape.J) req_row95.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row95.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row95.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row95 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row95, fits_row95, [2336, 2345, 2370, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdSources4. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row96 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,4,1,514639,2049⟩

private theorem fits_row96 : TerminalWitness.Fits req_row96 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row96.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row96.shape.m-2*req_row96.shape.J) req_row96.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row96.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row96.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row96 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row96, fits_row96, [2341, 2364, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row97 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,4,1,514639,4097⟩

private theorem fits_row97 : TerminalWitness.Fits req_row97 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row97.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row97.shape.m-2*req_row97.shape.J) req_row97.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row97.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row97.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row97 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row97, fits_row97, [2345, 2380, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row98 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,4,1,514639,8193⟩

private theorem fits_row98 : TerminalWitness.Fits req_row98 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row98.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row98.shape.m-2*req_row98.shape.J) req_row98.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row98.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row98.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row98 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row98, fits_row98, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row99 : Request :=
  ⟨⟨⟨1200,1669,378,121332⟩,53798525730816,221264762670⟩,150,4,1,514639,16385⟩

private theorem fits_row99 : TerminalWitness.Fits req_row99 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row99.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row99.shape.m-2*req_row99.shape.J) req_row99.shape.J = 6*53798525730816 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row99.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row99.shape = 53798525730816
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row99 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row99, fits_row99, [2338, 2353, 2397, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row100 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,4,1,514639,32769⟩

private theorem fits_row100 : TerminalWitness.Fits req_row100 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row100.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row100.shape.m-2*req_row100.shape.J) req_row100.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row100.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row100.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row100 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row100, fits_row100, [2337, 2348, 2381, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row101 : Request :=
  ⟨⟨⟨2300,3208,702,64247⟩,369170633195520,2933547980091⟩,45,5,1,643299,1⟩

private theorem fits_row101 : TerminalWitness.Fits req_row101 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row101.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row101.shape.m-2*req_row101.shape.J) req_row101.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row101.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row101.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row101 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row101, fits_row101, [2345, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row102 : Request :=
  ⟨⟨⟨2800,3905,854,81311⟩,665461916958720,6434729640882⟩,63,5,1,643299,3⟩

private theorem fits_row102 : TerminalWitness.Fits req_row102 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row102.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row102.shape.m-2*req_row102.shape.J) req_row102.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row102.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row102.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row102 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row102, fits_row102, [2337, 2348, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row103 : Request :=
  ⟨⟨⟨2300,3208,702,57109⟩,369170633195520,2933547980091⟩,45,5,1,643299,6⟩

private theorem fits_row103 : TerminalWitness.Fits req_row103 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row103.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row103.shape.m-2*req_row103.shape.J) req_row103.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row103.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row103.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row103 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row103, fits_row103, [2351, 2402, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row104 : Request :=
  ⟨⟨⟨2600,3626,793,72277⟩,532875289296896,4784491173220⟩,63,5,1,643299,10⟩

private theorem fits_row104 : TerminalWitness.Fits req_row104 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row104.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row104.shape.m-2*req_row104.shape.J) req_row104.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row104.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row104.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row104 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row104, fits_row104, [2347, 2387, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row105 : Request :=
  ⟨⟨⟨2800,3905,854,57109⟩,665461916958720,6434729640882⟩,63,5,1,643299,15⟩

private theorem fits_row105 : TerminalWitness.Fits req_row105 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row105.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row105.shape.m-2*req_row105.shape.J) req_row105.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row105.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row105.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row105 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row105, fits_row105, [2342, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row106 : Request :=
  ⟨⟨⟨2800,3905,854,45124⟩,665461916958720,6434729640882⟩,63,5,1,643299,21⟩

private theorem fits_row106 : TerminalWitness.Fits req_row106 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row106.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row106.shape.m-2*req_row106.shape.J) req_row106.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row106.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row106.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row106 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row106, fits_row106, [2337, 2348, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row107 : Request :=
  ⟨⟨⟨2600,3626,819,35655⟩,546063062138880,4905972788959⟩,63,5,1,643299,27⟩

private theorem fits_row107 : TerminalWitness.Fits req_row107 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row107.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row107.shape.m-2*req_row107.shape.J) req_row107.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row107.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row107.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row107 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row107, fits_row107, [2339, 2355, 2400, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row108 : Request :=
  ⟨⟨⟨2800,3905,882,35655⟩,681932636815360,6598128215989⟩,85,5,1,643299,36⟩

private theorem fits_row108 : TerminalWitness.Fits req_row108 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row108.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row108.shape.m-2*req_row108.shape.J) req_row108.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row108.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row108.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row108 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row108, fits_row108, [2336, 2344, 2366, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row109 : Request :=
  ⟨⟨⟨2300,3207,724,28173⟩,377903408742400,3001726552718⟩,85,5,1,643299,48⟩

private theorem fits_row109 : TerminalWitness.Fits req_row109 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row109.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row109.shape.m-2*req_row109.shape.J) req_row109.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row109.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row109.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row109 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row109, fits_row109, [2341, 2364, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row110 : Request :=
  ⟨⟨⟨2600,3624,819,28173⟩,546063062138880,4897259437389⟩,115,5,1,643299,65⟩

private theorem fits_row110 : TerminalWitness.Fits req_row110 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row110.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row110.shape.m-2*req_row110.shape.J) req_row110.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row110.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row110.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row110 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row110, fits_row110, [2347, 2386, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row111 : Request :=
  ⟨⟨⟨2600,3623,793,35655⟩,532875289296896,4771760428124⟩,150,5,1,643299,97⟩

private theorem fits_row111 : TerminalWitness.Fits req_row111 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row111.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row111.shape.m-2*req_row111.shape.J) req_row111.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row111.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row111.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row111 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row111, fits_row111, [2361, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row112 : Request :=
  ⟨⟨⟨2800,3901,834,40072⟩,653560508579840,6296101689637⟩,195,5,1,643299,161⟩

private theorem fits_row112 : TerminalWitness.Fits req_row112 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row112.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row112.shape.m-2*req_row112.shape.J) req_row112.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row112.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row112.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row112 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row112, fits_row112, [2347, 2388, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row113 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,5,1,643299,257⟩

private theorem fits_row113 : TerminalWitness.Fits req_row113 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row113.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row113.shape.m-2*req_row113.shape.J) req_row113.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row113.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row113.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row113 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row113, fits_row113, [2345, 2380, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row114 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,5,1,643299,513⟩

private theorem fits_row114 : TerminalWitness.Fits req_row114 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row114.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row114.shape.m-2*req_row114.shape.J) req_row114.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row114.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row114.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row114 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row114, fits_row114, [2346, 2384, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row115 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,5,1,643299,513⟩

private theorem fits_row115 : TerminalWitness.Fits req_row115 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row115.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row115.shape.m-2*req_row115.shape.J) req_row115.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row115.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row115.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row115 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row115, fits_row115, [2349, 2395, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row116 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,5,1,643299,1025⟩

private theorem fits_row116 : TerminalWitness.Fits req_row116 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row116.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row116.shape.m-2*req_row116.shape.J) req_row116.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row116.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row116.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row116 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row116, fits_row116, [2338, 2352, 2392, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row117 : Request :=
  ⟨⟨⟨2800,3896,812,157727⟩,640331821875200,6140432144913⟩,325,5,1,643299,4097⟩

private theorem fits_row117 : TerminalWitness.Fits req_row117 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row117.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row117.shape.m-2*req_row117.shape.J) req_row117.shape.J = 6*640331821875200 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row117.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row117.shape = 640331821875200
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row117 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row117, fits_row117, [2339, 2357, 2410, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row118 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,5,1,643299,8193⟩

private theorem fits_row118 : TerminalWitness.Fits req_row118 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row118.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row118.shape.m-2*req_row118.shape.J) req_row118.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row118.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row118.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row118 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row118, fits_row118, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row119 : Request :=
  ⟨⟨⟨2000,2782,596,194349⟩,238428431581184,1632591172707⟩,250,5,1,643299,16385⟩

private theorem fits_row119 : TerminalWitness.Fits req_row119 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row119.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row119.shape.m-2*req_row119.shape.J) req_row119.shape.J = 6*238428431581184 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row119.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row119.shape = 238428431581184
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row119 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row119, fits_row119, [2340, 2360, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdSources5. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row120 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,5,1,643299,32769⟩

private theorem fits_row120 : TerminalWitness.Fits req_row120 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row120.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row120.shape.m-2*req_row120.shape.J) req_row120.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row120.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row120.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row120 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row120, fits_row120, [2337, 2348, 2381, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row121 : Request :=
  ⟨⟨⟨2800,3905,854,72277⟩,665461916958720,6434729640882⟩,85,6,1,771959,1⟩

private theorem fits_row121 : TerminalWitness.Fits req_row121 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row121.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row121.shape.m-2*req_row121.shape.J) req_row121.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row121.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row121.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row121 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row121, fits_row121, [2338, 2352, 2392, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row122 : Request :=
  ⟨⟨⟨2300,3207,724,50764⟩,377903408742400,3001726552718⟩,63,6,1,771959,3⟩

private theorem fits_row122 : TerminalWitness.Fits req_row122 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row122.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row122.shape.m-2*req_row122.shape.J) req_row122.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row122.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row122.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row122 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row122, fits_row122, [2340, 2360, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row123 : Request :=
  ⟨⟨⟨2800,3905,882,64247⟩,681932636815360,6598128215989⟩,85,6,1,771959,6⟩

private theorem fits_row123 : TerminalWitness.Fits req_row123 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row123.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row123.shape.m-2*req_row123.shape.J) req_row123.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row123.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row123.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row123 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row123, fits_row123, [2342, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row124 : Request :=
  ⟨⟨⟨2300,3207,702,45124⟩,369170633195520,2930605494152⟩,63,6,1,771959,10⟩

private theorem fits_row124 : TerminalWitness.Fits req_row124 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row124.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row124.shape.m-2*req_row124.shape.J) req_row124.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row124.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row124.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row124 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row124, fits_row124, [2344, 2375, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row125 : Request :=
  ⟨⟨⟨2300,3207,702,40111⟩,369170633195520,2930605494152⟩,63,6,1,771959,15⟩

private theorem fits_row125 : TerminalWitness.Fits req_row125 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row125.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row125.shape.m-2*req_row125.shape.J) req_row125.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row125.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row125.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row125 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row125, fits_row125, [2343, 2372, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row126 : Request :=
  ⟨⟨⟨2800,3905,882,45124⟩,681932636815360,6598128215989⟩,85,6,1,771959,21⟩

private theorem fits_row126 : TerminalWitness.Fits req_row126 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row126.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row126.shape.m-2*req_row126.shape.J) req_row126.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row126.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row126.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row126 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row126, fits_row126, [2345, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row127 : Request :=
  ⟨⟨⟨2600,3625,819,40111⟩,546063062138880,4901614794409⟩,85,6,1,771959,27⟩

private theorem fits_row127 : TerminalWitness.Fits req_row127 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row127.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row127.shape.m-2*req_row127.shape.J) req_row127.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row127.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row127.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row127 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row127, fits_row127, [2345, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row128 : Request :=
  ⟨⟨⟨2300,3207,702,35655⟩,369170633195520,2930605494152⟩,85,6,1,771959,36⟩

private theorem fits_row128 : TerminalWitness.Fits req_row128 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row128.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row128.shape.m-2*req_row128.shape.J) req_row128.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row128.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row128.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row128 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row128, fits_row128, [2337, 2348, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row129 : Request :=
  ⟨⟨⟨2800,3903,882,35655⟩,681932636815360,6587245977411⟩,115,6,1,771959,48⟩

private theorem fits_row129 : TerminalWitness.Fits req_row129 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row129.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row129.shape.m-2*req_row129.shape.J) req_row129.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row129.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row129.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row129 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row129, fits_row129, [2348, 2390, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row130 : Request :=
  ⟨⟨⟨2300,3206,724,31694⟩,377903408742400,2998712046218⟩,115,6,1,771959,65⟩

private theorem fits_row130 : TerminalWitness.Fits req_row130 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row130.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row130.shape.m-2*req_row130.shape.J) req_row130.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row130.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row130.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row130 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row130, fits_row130, [2339, 2356, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row131 : Request :=
  ⟨⟨⟨2600,3623,793,31694⟩,532875289296896,4771760428124⟩,150,6,1,771959,97⟩

private theorem fits_row131 : TerminalWitness.Fits req_row131 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row131.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row131.shape.m-2*req_row131.shape.J) req_row131.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row131.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row131.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row131 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row131, fits_row131, [2344, 2375, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row132 : Request :=
  ⟨⟨⟨2600,3621,793,45081⟩,532875289296896,4763286079225⟩,195,6,1,771959,161⟩

private theorem fits_row132 : TerminalWitness.Fits req_row132 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row132.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row132.shape.m-2*req_row132.shape.J) req_row132.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row132.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row132.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row132 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row132, fits_row132, [2341, 2364, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row133 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,6,1,771959,257⟩

private theorem fits_row133 : TerminalWitness.Fits req_row133 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row133.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row133.shape.m-2*req_row133.shape.J) req_row133.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row133.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row133.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row133 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row133, fits_row133, [2351, 2403, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row134 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,6,1,771959,513⟩

private theorem fits_row134 : TerminalWitness.Fits req_row134 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row134.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row134.shape.m-2*req_row134.shape.J) req_row134.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row134.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row134.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row134 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row134, fits_row134, [2352, 2406, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row135 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,6,1,771959,1025⟩

private theorem fits_row135 : TerminalWitness.Fits req_row135 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row135.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row135.shape.m-2*req_row135.shape.J) req_row135.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row135.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row135.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row135 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row135, fits_row135, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeOrdSources0. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinBridgeOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row0 : Request :=
  ⟨⟨⟨2800,3906,882,28173⟩,681932636815360,6603573924229⟩,32,1,1,128638,36⟩

private theorem fits_row0 : TerminalWitness.Fits req_row0 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row0.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row0.shape.m-2*req_row0.shape.J) req_row0.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row0.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row0.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row0 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row0, fits_row0, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row1 : Request :=
  ⟨⟨⟨2600,3626,793,28173⟩,532875289296896,4784491173220⟩,63,1,1,128638,48⟩

private theorem fits_row1 : TerminalWitness.Fits req_row1 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row1.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row1.shape.m-2*req_row1.shape.J) req_row1.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row1.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row1.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row1 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row1, fits_row1, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row2 : Request :=
  ⟨⟨⟨2600,3626,819,25043⟩,546063062138880,4905972788959⟩,63,1,1,128638,48⟩

private theorem fits_row2 : TerminalWitness.Fits req_row2 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row2.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row2.shape.m-2*req_row2.shape.J) req_row2.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row2.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row2.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row2 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row2, fits_row2, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row3 : Request :=
  ⟨⟨⟨2300,3207,702,25043⟩,369170633195520,2930605494152⟩,85,1,1,128638,65⟩

private theorem fits_row3 : TerminalWitness.Fits req_row3 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row3.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row3.shape.m-2*req_row3.shape.J) req_row3.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row3.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row3.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row3 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row3, fits_row3, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row4 : Request :=
  ⟨⟨⟨2800,3902,854,35655⟩,665461916958720,6418829718882⟩,150,1,1,128638,97⟩

private theorem fits_row4 : TerminalWitness.Fits req_row4 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row4.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row4.shape.m-2*req_row4.shape.J) req_row4.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row4.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row4.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row4 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row4, fits_row4, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row5 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,1,1,128638,161⟩

private theorem fits_row5 : TerminalWitness.Fits req_row5 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row5.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row5.shape.m-2*req_row5.shape.J) req_row5.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row5.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row5.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row5 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row5, fits_row5, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row6 : Request :=
  ⟨⟨⟨2300,3203,724,45124⟩,377903408742400,2989680899568⟩,195,1,1,128638,257⟩

private theorem fits_row6 : TerminalWitness.Fits req_row6 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row6.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row6.shape.m-2*req_row6.shape.J) req_row6.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row6.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row6.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row6 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row6, fits_row6, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row7 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,1,1,128638,513⟩

private theorem fits_row7 : TerminalWitness.Fits req_row7 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row7.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row7.shape.m-2*req_row7.shape.J) req_row7.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row7.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row7.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row7 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row7, fits_row7, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row8 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,1,1,128638,513⟩

private theorem fits_row8 : TerminalWitness.Fits req_row8 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row8.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row8.shape.m-2*req_row8.shape.J) req_row8.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row8.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row8.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row8 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row8, fits_row8, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row9 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,1,1,128638,1025⟩

private theorem fits_row9 : TerminalWitness.Fits req_row9 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row9.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row9.shape.m-2*req_row9.shape.J) req_row9.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row9.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row9.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row9 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row9, fits_row9, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row10 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,1,1,128638,2049⟩

private theorem fits_row10 : TerminalWitness.Fits req_row10 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row10.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row10.shape.m-2*req_row10.shape.J) req_row10.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row10.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row10.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row10 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row10, fits_row10, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row11 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,1,1,128638,4097⟩

private theorem fits_row11 : TerminalWitness.Fits req_row11 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row11.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row11.shape.m-2*req_row11.shape.J) req_row11.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row11.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row11.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row11 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row11, fits_row11, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row12 : Request :=
  ⟨⟨⟨1000,1391,298,53925⟩,29875017875456,102347572200⟩,115,1,1,128638,8193⟩

private theorem fits_row12 : TerminalWitness.Fits req_row12 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row12.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row12.shape.m-2*req_row12.shape.J) req_row12.shape.J = 6*29875017875456 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row12.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row12.shape = 29875017875456
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row12 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row12, fits_row12, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row13 : Request :=
  ⟨⟨⟨720,1001,220,67332⟩,11385734430720,28064233768⟩,85,1,1,128638,16385⟩

private theorem fits_row13 : TerminalWitness.Fits req_row13 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row13.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row13.shape.m-2*req_row13.shape.J) req_row13.shape.J = 6*11385734430720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row13.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row13.shape = 11385734430720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row13 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row13, fits_row13, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row14 : Request :=
  ⟨⟨⟨720,1001,215,94584⟩,11188961280000,27567674131⟩,85,1,1,128638,32769⟩

private theorem fits_row14 : TerminalWitness.Fits req_row14 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row14.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row14.shape.m-2*req_row14.shape.J) req_row14.shape.J = 6*11188961280000 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row14.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row14.shape = 11188961280000
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row14 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row14, fits_row14, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row15 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,15,2,1,257277,27⟩

private theorem fits_row15 : TerminalWitness.Fits req_row15 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row15.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row15.shape.m-2*req_row15.shape.J) req_row15.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row15.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row15.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row15 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row15, fits_row15, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row16 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,22,2,1,257277,29⟩

private theorem fits_row16 : TerminalWitness.Fits req_row16 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row16.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row16.shape.m-2*req_row16.shape.J) req_row16.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row16.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row16.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row16 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row16, fits_row16, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row17 : Request :=
  ⟨⟨⟨2600,3627,819,31694⟩,546063062138880,4910333421859⟩,32,2,1,257277,33⟩

private theorem fits_row17 : TerminalWitness.Fits req_row17 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row17.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row17.shape.m-2*req_row17.shape.J) req_row17.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row17.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row17.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row17 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row17, fits_row17, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row18 : Request :=
  ⟨⟨⟨2800,3906,882,28173⟩,681932636815360,6603573924229⟩,32,2,1,257277,33⟩

private theorem fits_row18 : TerminalWitness.Fits req_row18 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row18.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row18.shape.m-2*req_row18.shape.J) req_row18.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row18.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row18.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row18 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row18, fits_row18, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row19 : Request :=
  ⟨⟨⟨2800,3906,882,31694⟩,681932636815360,6603573924229⟩,45,2,1,257277,36⟩

private theorem fits_row19 : TerminalWitness.Fits req_row19 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row19.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row19.shape.m-2*req_row19.shape.J) req_row19.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row19.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row19.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row19 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row19, fits_row19, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row20 : Request :=
  ⟨⟨⟨2300,3208,702,25043⟩,369170633195520,2933547980091⟩,45,2,1,257277,41⟩

private theorem fits_row20 : TerminalWitness.Fits req_row20 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row20.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row20.shape.m-2*req_row20.shape.J) req_row20.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row20.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row20.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row20 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row20, fits_row20, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row21 : Request :=
  ⟨⟨⟨2300,3208,724,22261⟩,377903408742400,3004743122568⟩,45,2,1,257277,41⟩

private theorem fits_row21 : TerminalWitness.Fits req_row21 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row21.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row21.shape.m-2*req_row21.shape.J) req_row21.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row21.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row21.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row21 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row21, fits_row21, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row22 : Request :=
  ⟨⟨⟨2300,3207,702,28173⟩,369170633195520,2930605494152⟩,63,2,1,257277,48⟩

private theorem fits_row22 : TerminalWitness.Fits req_row22 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row22.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row22.shape.m-2*req_row22.shape.J) req_row22.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row22.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row22.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row22 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row22, fits_row22, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row23 : Request :=
  ⟨⟨⟨2300,3207,724,25043⟩,377903408742400,3001726552718⟩,63,2,1,257277,48⟩

private theorem fits_row23 : TerminalWitness.Fits req_row23 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row23.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row23.shape.m-2*req_row23.shape.J) req_row23.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row23.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row23.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row23 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row23, fits_row23, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinBridgeOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeOrdSources1. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinBridgeOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row24 : Request :=
  ⟨⟨⟨2800,3905,854,31694⟩,665461916958720,6434729640882⟩,85,2,1,257277,51⟩

private theorem fits_row24 : TerminalWitness.Fits req_row24 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row24.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row24.shape.m-2*req_row24.shape.J) req_row24.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row24.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row24.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row24 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row24, fits_row24, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row25 : Request :=
  ⟨⟨⟨2600,3625,775,31694⟩,523640687820800,4695421657977⟩,85,2,1,257277,57⟩

private theorem fits_row25 : TerminalWitness.Fits req_row25 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row25.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row25.shape.m-2*req_row25.shape.J) req_row25.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row25.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row25.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row25 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row25, fits_row25, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row26 : Request :=
  ⟨⟨⟨2600,3625,819,25043⟩,546063062138880,4901614794409⟩,85,2,1,257277,57⟩

private theorem fits_row26 : TerminalWitness.Fits req_row26 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row26.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row26.shape.m-2*req_row26.shape.J) req_row26.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row26.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row26.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row26 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row26, fits_row26, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row27 : Request :=
  ⟨⟨⟨2300,3207,702,28173⟩,369170633195520,2930605494152⟩,85,2,1,257277,61⟩

private theorem fits_row27 : TerminalWitness.Fits req_row27 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row27.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row27.shape.m-2*req_row27.shape.J) req_row27.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row27.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row27.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row27 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row27, fits_row27, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row28 : Request :=
  ⟨⟨⟨2300,3207,724,25043⟩,377903408742400,3001726552718⟩,85,2,1,257277,61⟩

private theorem fits_row28 : TerminalWitness.Fits req_row28 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row28.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row28.shape.m-2*req_row28.shape.J) req_row28.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row28.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row28.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row28 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row28, fits_row28, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row29 : Request :=
  ⟨⟨⟨2800,3903,854,35655⟩,665461916958720,6424126719762⟩,115,2,1,257277,65⟩

private theorem fits_row29 : TerminalWitness.Fits req_row29 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row29.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row29.shape.m-2*req_row29.shape.J) req_row29.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row29.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row29.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row29 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row29, fits_row29, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row30 : Request :=
  ⟨⟨⟨2800,3903,882,31694⟩,681932636815360,6587245977411⟩,115,2,1,257277,65⟩

private theorem fits_row30 : TerminalWitness.Fits req_row30 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row30.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row30.shape.m-2*req_row30.shape.J) req_row30.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row30.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row30.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row30 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row30, fits_row30, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row31 : Request :=
  ⟨⟨⟨2300,3206,724,31694⟩,377903408742400,2998712046218⟩,115,2,1,257277,81⟩

private theorem fits_row31 : TerminalWitness.Fits req_row31 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row31.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row31.shape.m-2*req_row31.shape.J) req_row31.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row31.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row31.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row31 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row31, fits_row31, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row32 : Request :=
  ⟨⟨⟨2800,3902,834,40111⟩,653560508579840,6301295063987⟩,150,2,1,257277,97⟩

private theorem fits_row32 : TerminalWitness.Fits req_row32 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row32.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row32.shape.m-2*req_row32.shape.J) req_row32.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row32.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row32.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row32 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row32, fits_row32, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row33 : Request :=
  ⟨⟨⟨2800,3902,854,31694⟩,665461916958720,6418829718882⟩,150,2,1,257277,97⟩

private theorem fits_row33 : TerminalWitness.Fits req_row33 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row33.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row33.shape.m-2*req_row33.shape.J) req_row33.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row33.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row33.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row33 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row33, fits_row33, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row34 : Request :=
  ⟨⟨⟨1450,2020,432,25043⟩,90926432911360,453693330393⟩,85,2,1,257277,121⟩

private theorem fits_row34 : TerminalWitness.Fits req_row34 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row34.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row34.shape.m-2*req_row34.shape.J) req_row34.shape.J = 6*90926432911360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row34.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row34.shape = 90926432911360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row34 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row34, fits_row34, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row35 : Request :=
  ⟨⟨⟨2600,3623,793,28173⟩,532875289296896,4771760428124⟩,150,2,1,257277,121⟩

private theorem fits_row35 : TerminalWitness.Fits req_row35 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row35.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row35.shape.m-2*req_row35.shape.J) req_row35.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row35.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row35.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row35 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row35, fits_row35, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row36 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,2,1,257277,161⟩

private theorem fits_row36 : TerminalWitness.Fits req_row36 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row36.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row36.shape.m-2*req_row36.shape.J) req_row36.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row36.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row36.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row36 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row36, fits_row36, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row37 : Request :=
  ⟨⟨⟨2300,3203,702,50764⟩,369170633195520,2918855628076⟩,195,2,1,257277,257⟩

private theorem fits_row37 : TerminalWitness.Fits req_row37 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row37.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row37.shape.m-2*req_row37.shape.J) req_row37.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row37.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row37.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row37 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row37, fits_row37, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row38 : Request :=
  ⟨⟨⟨3000,4178,894,64247⟩,804053213511680,8288484232853⟩,250,2,1,257277,257⟩

private theorem fits_row38 : TerminalWitness.Fits req_row38 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row38.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row38.shape.m-2*req_row38.shape.J) req_row38.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row38.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row38.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row38 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row38, fits_row38, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row39 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,2,1,257277,513⟩

private theorem fits_row39 : TerminalWitness.Fits req_row39 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row39.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row39.shape.m-2*req_row39.shape.J) req_row39.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row39.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row39.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row39 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row39, fits_row39, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row40 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,2,1,257277,1025⟩

private theorem fits_row40 : TerminalWitness.Fits req_row40 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row40.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row40.shape.m-2*req_row40.shape.J) req_row40.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row40.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row40.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row40 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row40, fits_row40, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row41 : Request :=
  ⟨⟨⟨3000,4175,894,127905⟩,804053213511680,8269353083383⟩,325,2,1,257277,1025⟩

private theorem fits_row41 : TerminalWitness.Fits req_row41 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row41.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row41.shape.m-2*req_row41.shape.J) req_row41.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row41.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row41.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row41 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row41, fits_row41, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row42 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,2,1,257277,2049⟩

private theorem fits_row42 : TerminalWitness.Fits req_row42 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row42.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row42.shape.m-2*req_row42.shape.J) req_row42.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row42.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row42.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row42 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row42, fits_row42, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row43 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,2,1,257277,4097⟩

private theorem fits_row43 : TerminalWitness.Fits req_row43 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row43.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row43.shape.m-2*req_row43.shape.J) req_row43.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row43.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row43.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row43 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row43, fits_row43, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row44 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,2,1,257277,8193⟩

private theorem fits_row44 : TerminalWitness.Fits req_row44 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row44.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row44.shape.m-2*req_row44.shape.J) req_row44.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row44.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row44.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row44 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row44, fits_row44, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row45 : Request :=
  ⟨⟨⟨1200,1669,378,121332⟩,53798525730816,221264762670⟩,150,2,1,257277,16385⟩

private theorem fits_row45 : TerminalWitness.Fits req_row45 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row45.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row45.shape.m-2*req_row45.shape.J) req_row45.shape.J = 6*53798525730816 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row45.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row45.shape = 53798525730816
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row45 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row45, fits_row45, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row46 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,2,1,257277,32769⟩

private theorem fits_row46 : TerminalWitness.Fits req_row46 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row46.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row46.shape.m-2*req_row46.shape.J) req_row46.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row46.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row46.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row46 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row46, fits_row46, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row47 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,22,2,1,299312,27⟩

private theorem fits_row47 : TerminalWitness.Fits req_row47 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row47.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row47.shape.m-2*req_row47.shape.J) req_row47.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row47.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row47.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row47 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row47, fits_row47, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinBridgeOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeOrdSources2. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinBridgeOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row48 : Request :=
  ⟨⟨⟨2600,3628,793,45124⟩,532875289296896,4792991160379⟩,15,2,1,302577,25⟩

private theorem fits_row48 : TerminalWitness.Fits req_row48 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row48.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row48.shape.m-2*req_row48.shape.J) req_row48.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row48.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row48.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row48 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row48, fits_row48, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row49 : Request :=
  ⟨⟨⟨2800,3907,854,130242⟩,665461916958720,6445344460182⟩,22,3,1,385916,10⟩

private theorem fits_row49 : TerminalWitness.Fits req_row49 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row49.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row49.shape.m-2*req_row49.shape.J) req_row49.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row49.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row49.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row49 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row49, fits_row49, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row50 : Request :=
  ⟨⟨⟨2600,3628,793,115771⟩,532875289296896,4792991160379⟩,22,3,1,385916,13⟩

private theorem fits_row50 : TerminalWitness.Fits req_row50 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row50.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row50.shape.m-2*req_row50.shape.J) req_row50.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row50.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row50.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row50 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row50, fits_row50, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row51 : Request :=
  ⟨⟨⟨2600,3628,793,102908⟩,532875289296896,4792991160379⟩,22,3,1,385916,15⟩

private theorem fits_row51 : TerminalWitness.Fits req_row51 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row51.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row51.shape.m-2*req_row51.shape.J) req_row51.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row51.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row51.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row51 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row51, fits_row51, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row52 : Request :=
  ⟨⟨⟨2600,3628,793,81311⟩,532875289296896,4792991160379⟩,22,3,1,385916,17⟩

private theorem fits_row52 : TerminalWitness.Fits req_row52 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row52.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row52.shape.m-2*req_row52.shape.J) req_row52.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row52.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row52.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row52 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row52, fits_row52, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row53 : Request :=
  ⟨⟨⟨2800,3907,854,72277⟩,665461916958720,6445344460182⟩,22,3,1,385916,18⟩

private theorem fits_row53 : TerminalWitness.Fits req_row53 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row53.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row53.shape.m-2*req_row53.shape.J) req_row53.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row53.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row53.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row53 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row53, fits_row53, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row54 : Request :=
  ⟨⟨⟨2600,3628,793,57109⟩,532875289296896,4792991160379⟩,22,3,1,385916,21⟩

private theorem fits_row54 : TerminalWitness.Fits req_row54 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row54.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row54.shape.m-2*req_row54.shape.J) req_row54.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row54.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row54.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row54 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row54, fits_row54, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row55 : Request :=
  ⟨⟨⟨2800,3906,854,64247⟩,665461916958720,6440035562832⟩,32,3,1,385916,24⟩

private theorem fits_row55 : TerminalWitness.Fits req_row55 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row55.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row55.shape.m-2*req_row55.shape.J) req_row55.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row55.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row55.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row55 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row55, fits_row55, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row56 : Request :=
  ⟨⟨⟨2800,3906,854,40111⟩,665461916958720,6440035562832⟩,32,3,1,385916,27⟩

private theorem fits_row56 : TerminalWitness.Fits req_row56 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row56.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row56.shape.m-2*req_row56.shape.J) req_row56.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row56.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row56.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row56 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row56, fits_row56, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row57 : Request :=
  ⟨⟨⟨2800,3906,854,35655⟩,665461916958720,6440035562832⟩,45,3,1,385916,32⟩

private theorem fits_row57 : TerminalWitness.Fits req_row57 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row57.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row57.shape.m-2*req_row57.shape.J) req_row57.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row57.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row57.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row57 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row57, fits_row57, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row58 : Request :=
  ⟨⟨⟨2300,3208,724,28173⟩,377903408742400,3004743122568⟩,45,3,1,385916,36⟩

private theorem fits_row58 : TerminalWitness.Fits req_row58 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row58.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row58.shape.m-2*req_row58.shape.J) req_row58.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row58.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row58.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row58 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row58, fits_row58, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row59 : Request :=
  ⟨⟨⟨2600,3626,793,28173⟩,532875289296896,4784491173220⟩,63,3,1,385916,42⟩

private theorem fits_row59 : TerminalWitness.Fits req_row59 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row59.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row59.shape.m-2*req_row59.shape.J) req_row59.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row59.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row59.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row59 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row59, fits_row59, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row60 : Request :=
  ⟨⟨⟨2800,3905,854,31694⟩,665461916958720,6434729640882⟩,85,3,1,385916,48⟩

private theorem fits_row60 : TerminalWitness.Fits req_row60 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row60.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row60.shape.m-2*req_row60.shape.J) req_row60.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row60.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row60.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row60 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row60, fits_row60, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row61 : Request :=
  ⟨⟨⟨2000,2788,630,28173⟩,248682526801920,1716449496361⟩,85,3,1,385916,65⟩

private theorem fits_row61 : TerminalWitness.Fits req_row61 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row61.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row61.shape.m-2*req_row61.shape.J) req_row61.shape.J = 6*248682526801920 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row61.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row61.shape = 248682526801920
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row61 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row61, fits_row61, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row62 : Request :=
  ⟨⟨⟨2800,3903,854,31694⟩,665461916958720,6424126719762⟩,115,3,1,385916,65⟩

private theorem fits_row62 : TerminalWitness.Fits req_row62 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row62.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row62.shape.m-2*req_row62.shape.J) req_row62.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row62.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row62.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row62 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row62, fits_row62, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row63 : Request :=
  ⟨⟨⟨2000,2787,630,31694⟩,248682526801920,1714466862180⟩,115,3,1,385916,97⟩

private theorem fits_row63 : TerminalWitness.Fits req_row63 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row63.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row63.shape.m-2*req_row63.shape.J) req_row63.shape.J = 6*248682526801920 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row63.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row63.shape = 248682526801920
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row63 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row63, fits_row63, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row64 : Request :=
  ⟨⟨⟨2600,3623,819,35655⟩,546063062138880,4892906717079⟩,150,3,1,385916,97⟩

private theorem fits_row64 : TerminalWitness.Fits req_row64 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row64.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row64.shape.m-2*req_row64.shape.J) req_row64.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row64.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row64.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row64 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row64, fits_row64, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row65 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,3,1,385916,161⟩

private theorem fits_row65 : TerminalWitness.Fits req_row65 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row65.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row65.shape.m-2*req_row65.shape.J) req_row65.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row65.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row65.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row65 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row65, fits_row65, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row66 : Request :=
  ⟨⟨⟨2300,3203,702,50764⟩,369170633195520,2918855628076⟩,195,3,1,385916,257⟩

private theorem fits_row66 : TerminalWitness.Fits req_row66 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row66.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row66.shape.m-2*req_row66.shape.J) req_row66.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row66.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row66.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row66 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row66, fits_row66, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row67 : Request :=
  ⟨⟨⟨3000,4178,894,64247⟩,804053213511680,8288484232853⟩,250,3,1,385916,257⟩

private theorem fits_row67 : TerminalWitness.Fits req_row67 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row67.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row67.shape.m-2*req_row67.shape.J) req_row67.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row67.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row67.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row67 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row67, fits_row67, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row68 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,3,1,385916,513⟩

private theorem fits_row68 : TerminalWitness.Fits req_row68 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row68.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row68.shape.m-2*req_row68.shape.J) req_row68.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row68.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row68.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row68 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row68, fits_row68, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row69 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,3,1,385916,1025⟩

private theorem fits_row69 : TerminalWitness.Fits req_row69 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row69.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row69.shape.m-2*req_row69.shape.J) req_row69.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row69.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row69.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row69 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row69, fits_row69, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row70 : Request :=
  ⟨⟨⟨3000,4175,894,127905⟩,804053213511680,8269353083383⟩,325,3,1,385916,1025⟩

private theorem fits_row70 : TerminalWitness.Fits req_row70 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row70.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row70.shape.m-2*req_row70.shape.J) req_row70.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row70.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row70.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row70 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row70, fits_row70, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row71 : Request :=
  ⟨⟨⟨1750,2435,522,70068⟩,159899889172480,959076692411⟩,195,3,1,385916,2049⟩

private theorem fits_row71 : TerminalWitness.Fits req_row71 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row71.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row71.shape.m-2*req_row71.shape.J) req_row71.shape.J = 6*159899889172480 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row71.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row71.shape = 159899889172480
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row71 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row71, fits_row71, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinBridgeOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeOrdSources3. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinBridgeOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row72 : Request :=
  ⟨⟨⟨2800,3896,812,157727⟩,640331821875200,6140432144913⟩,325,3,1,385916,4097⟩

private theorem fits_row72 : TerminalWitness.Fits req_row72 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row72.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row72.shape.m-2*req_row72.shape.J) req_row72.shape.J = 6*640331821875200 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row72.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row72.shape = 640331821875200
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row72 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row72, fits_row72, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row73 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,3,1,385916,8193⟩

private theorem fits_row73 : TerminalWitness.Fits req_row73 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row73.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row73.shape.m-2*req_row73.shape.J) req_row73.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row73.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row73.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row73 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row73, fits_row73, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row74 : Request :=
  ⟨⟨⟨2000,2782,596,194349⟩,238428431581184,1632591172707⟩,250,3,1,385916,16385⟩

private theorem fits_row74 : TerminalWitness.Fits req_row74 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row74.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row74.shape.m-2*req_row74.shape.J) req_row74.shape.J = 6*238428431581184 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row74.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row74.shape = 238428431581184
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row74 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row74, fits_row74, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row75 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,3,1,385916,32769⟩

private theorem fits_row75 : TerminalWitness.Fits req_row75 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row75.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row75.shape.m-2*req_row75.shape.J) req_row75.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row75.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row75.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row75 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row75, fits_row75, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row76 : Request :=
  ⟨⟨⟨2800,3906,854,130242⟩,665461916958720,6440035562832⟩,45,4,1,514555,1⟩

private theorem fits_row76 : TerminalWitness.Fits req_row76 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row76.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row76.shape.m-2*req_row76.shape.J) req_row76.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row76.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row76.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row76 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row76, fits_row76, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row77 : Request :=
  ⟨⟨⟨2300,3209,702,91474⟩,369170633195520,2936492475204⟩,32,4,1,514555,3⟩

private theorem fits_row77 : TerminalWitness.Fits req_row77 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row77.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row77.shape.m-2*req_row77.shape.J) req_row77.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row77.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row77.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row77 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row77, fits_row77, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row78 : Request :=
  ⟨⟨⟨2300,3209,702,81311⟩,369170633195520,2936492475204⟩,32,4,1,514555,6⟩

private theorem fits_row78 : TerminalWitness.Fits req_row78 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row78.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row78.shape.m-2*req_row78.shape.J) req_row78.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row78.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row78.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row78 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row78, fits_row78, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row79 : Request :=
  ⟨⟨⟨2800,3906,854,91474⟩,665461916958720,6440035562832⟩,45,4,1,514555,10⟩

private theorem fits_row79 : TerminalWitness.Fits req_row79 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row79.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row79.shape.m-2*req_row79.shape.J) req_row79.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row79.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row79.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row79 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row79, fits_row79, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row80 : Request :=
  ⟨⟨⟨2800,3906,854,72277⟩,665461916958720,6440035562832⟩,45,4,1,514555,15⟩

private theorem fits_row80 : TerminalWitness.Fits req_row80 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row80.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row80.shape.m-2*req_row80.shape.J) req_row80.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row80.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row80.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row80 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row80, fits_row80, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row81 : Request :=
  ⟨⟨⟨2800,3906,854,50764⟩,665461916958720,6440035562832⟩,45,4,1,514555,21⟩

private theorem fits_row81 : TerminalWitness.Fits req_row81 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row81.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row81.shape.m-2*req_row81.shape.J) req_row81.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row81.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row81.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row81 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row81, fits_row81, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row82 : Request :=
  ⟨⟨⟨2600,3627,793,35655⟩,532875289296896,4788739883894⟩,45,4,1,514555,27⟩

private theorem fits_row82 : TerminalWitness.Fits req_row82 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row82.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row82.shape.m-2*req_row82.shape.J) req_row82.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row82.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row82.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row82 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row82, fits_row82, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row83 : Request :=
  ⟨⟨⟨2600,3626,793,31694⟩,532875289296896,4784491173220⟩,63,4,1,514555,36⟩

private theorem fits_row83 : TerminalWitness.Fits req_row83 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row83.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row83.shape.m-2*req_row83.shape.J) req_row83.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row83.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row83.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row83 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row83, fits_row83, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row84 : Request :=
  ⟨⟨⟨2600,3625,819,28173⟩,546063062138880,4901614794409⟩,85,4,1,514555,48⟩

private theorem fits_row84 : TerminalWitness.Fits req_row84 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row84.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row84.shape.m-2*req_row84.shape.J) req_row84.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row84.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row84.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row84 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row84, fits_row84, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row85 : Request :=
  ⟨⟨⟨2600,3624,819,31694⟩,546063062138880,4897259437389⟩,115,4,1,514555,65⟩

private theorem fits_row85 : TerminalWitness.Fits req_row85 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row85.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row85.shape.m-2*req_row85.shape.J) req_row85.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row85.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row85.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row85 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row85, fits_row85, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row86 : Request :=
  ⟨⟨⟨2000,2787,610,31694⟩,242679148707840,1672034111214⟩,115,4,1,514555,97⟩

private theorem fits_row86 : TerminalWitness.Fits req_row86 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row86.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row86.shape.m-2*req_row86.shape.J) req_row86.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row86.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row86.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row86 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row86, fits_row86, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row87 : Request :=
  ⟨⟨⟨2600,3623,793,35655⟩,532875289296896,4771760428124⟩,150,4,1,514555,97⟩

private theorem fits_row87 : TerminalWitness.Fits req_row87 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row87.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row87.shape.m-2*req_row87.shape.J) req_row87.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row87.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row87.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row87 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row87, fits_row87, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row88 : Request :=
  ⟨⟨⟨2600,3621,819,45081⟩,546063062138880,4884209183309⟩,195,4,1,514555,161⟩

private theorem fits_row88 : TerminalWitness.Fits req_row88 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row88.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row88.shape.m-2*req_row88.shape.J) req_row88.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row88.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row88.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row88 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row88, fits_row88, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row89 : Request :=
  ⟨⟨⟨2800,3901,834,40072⟩,653560508579840,6296101689637⟩,195,4,1,514555,161⟩

private theorem fits_row89 : TerminalWitness.Fits req_row89 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row89.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row89.shape.m-2*req_row89.shape.J) req_row89.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row89.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row89.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row89 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row89, fits_row89, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row90 : Request :=
  ⟨⟨⟨2300,3203,702,45124⟩,369170633195520,2918855628076⟩,195,4,1,514555,257⟩

private theorem fits_row90 : TerminalWitness.Fits req_row90 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row90.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row90.shape.m-2*req_row90.shape.J) req_row90.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row90.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row90.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row90 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row90, fits_row90, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row91 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,4,1,514555,257⟩

private theorem fits_row91 : TerminalWitness.Fits req_row91 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row91.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row91.shape.m-2*req_row91.shape.J) req_row91.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row91.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row91.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row91 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row91, fits_row91, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row92 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,4,1,514555,513⟩

private theorem fits_row92 : TerminalWitness.Fits req_row92 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row92.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row92.shape.m-2*req_row92.shape.J) req_row92.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row92.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row92.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row92 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row92, fits_row92, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row93 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,4,1,514555,513⟩

private theorem fits_row93 : TerminalWitness.Fits req_row93 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row93.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row93.shape.m-2*req_row93.shape.J) req_row93.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row93.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row93.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row93 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row93, fits_row93, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row94 : Request :=
  ⟨⟨⟨1450,2018,432,49853⟩,90926432911360,452250342305⟩,150,4,1,514555,1025⟩

private theorem fits_row94 : TerminalWitness.Fits req_row94 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row94.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row94.shape.m-2*req_row94.shape.J) req_row94.shape.J = 6*90926432911360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row94.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row94.shape = 90926432911360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row94 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row94, fits_row94, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row95 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,4,1,514555,1025⟩

private theorem fits_row95 : TerminalWitness.Fits req_row95 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row95.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row95.shape.m-2*req_row95.shape.J) req_row95.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row95.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row95.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row95 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row95, fits_row95, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinBridgeOrdSources

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinOrdSources2_9f4843440b3856dd

-- merge9 module CP_Batch_EarlyJoinOrdCells0_1c56aa75caa53c6e
section Merged_CP_Batch_EarlyJoinOrdCells0_1c56aa75caa53c6e

/- Transported from Checkpoint.EarlyJoinOrdCells0. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell0:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked0:cell0.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell1:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked1:cell1.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell2:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked2:cell2.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell3:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked3:cell3.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell4:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked4:cell4.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell5:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked5:cell5.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell6:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.marked⟩
theorem checked6:cell6.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell7:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.marked⟩
theorem checked7:cell7.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell8:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.marked⟩
theorem checked8:cell8.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell9:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked9:cell9.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell10:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.marked⟩
theorem checked10:cell10.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell11:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked11:cell11.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell12:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked12:cell12.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell13:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,27,some 35,128659,[],.affine⟩
theorem checked13:cell13.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell14:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,21,some 26,128659,[],.affine⟩
theorem checked14:cell14.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell15:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,15,some 20,128659,[],.affine⟩
theorem checked15:cell15.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell16:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,10,some 14,128659,[],.affine⟩
theorem checked16:cell16.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell17:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,6,some 9,128659,[],.affine⟩
theorem checked17:cell17.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell18:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,3,some 5,128659,[],.affine⟩
theorem checked18:cell18.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell19:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,1,some 2,128659,[],.affine⟩
theorem checked19:cell19.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell20:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,1,0,some 0,128659,[],.affine⟩
theorem checked20:cell20.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell21:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked21:cell21.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell22:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked22:cell22.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell23:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked23:cell23.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell24:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked24:cell24.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell25:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked25:cell25.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell26:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40,Checkpoint.EarlyJoinOrdSources.row41],.marked⟩
theorem checked26:cell26.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell27:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.marked⟩
theorem checked27:cell27.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell28:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.marked⟩
theorem checked28:cell28.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell29:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked29:cell29.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell30:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked30:cell30.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell31:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked31:cell31.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell32:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked32:cell32.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell33:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked33:cell33.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell34:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,27,some 35,257319,[Checkpoint.EarlyJoinOrdSources.row15],.marked⟩
theorem checked34:cell34.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell35:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,21,some 26,257319,[],.surface⟩
theorem checked35:cell35.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell36:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,15,some 20,257319,[],.surface⟩
theorem checked36:cell36.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell37:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,10,some 14,257319,[],.surface⟩
theorem checked37:cell37.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell38:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,6,some 9,257319,[],.surface⟩
theorem checked38:cell38.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell39:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,3,some 5,257319,[],.surface⟩
theorem checked39:cell39.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell40:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,1,some 2,257319,[],.surface⟩
theorem checked40:cell40.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell41:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,0,some 0,257319,[],.ambient⟩
theorem checked41:cell41.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell42:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked42:cell42.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell43:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked43:cell43.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell44:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked44:cell44.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell45:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.marked⟩
theorem checked45:cell45.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell46:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,2049,some 4096,385979,[Checkpoint.EarlyJoinOrdSources.row71],.marked⟩
theorem checked46:cell46.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell47:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,1025,some 2048,385979,[Checkpoint.EarlyJoinOrdSources.row69,Checkpoint.EarlyJoinOrdSources.row70],.marked⟩
theorem checked47:cell47.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell48:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,513,some 1024,385979,[Checkpoint.EarlyJoinOrdSources.row68],.marked⟩
theorem checked48:cell48.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell49:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,257,some 512,385979,[Checkpoint.EarlyJoinOrdSources.row67],.marked⟩
theorem checked49:cell49.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell50:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,161,some 256,385979,[Checkpoint.EarlyJoinOrdSources.row65],.marked⟩
theorem checked50:cell50.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell51:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,97,some 160,385979,[Checkpoint.EarlyJoinOrdSources.row64],.marked⟩
theorem checked51:cell51.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell52:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,65,some 96,385979,[Checkpoint.EarlyJoinOrdSources.row62],.marked⟩
theorem checked52:cell52.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell53:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,48,some 64,385979,[Checkpoint.EarlyJoinOrdSources.row60],.marked⟩
theorem checked53:cell53.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell54:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,36,some 47,385979,[Checkpoint.EarlyJoinOrdSources.row58],.marked⟩
theorem checked54:cell54.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell55:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,27,some 35,385979,[Checkpoint.EarlyJoinOrdSources.row56],.marked⟩
theorem checked55:cell55.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell56:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,21,some 26,385979,[Checkpoint.EarlyJoinOrdSources.row54],.marked⟩
theorem checked56:cell56.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell57:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,15,some 20,385979,[Checkpoint.EarlyJoinOrdSources.row51],.marked⟩
theorem checked57:cell57.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell58:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,13,some 14,385979,[Checkpoint.EarlyJoinOrdSources.row50],.surface⟩
theorem checked58:cell58.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell59:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,10,some 12,385979,[Checkpoint.EarlyJoinOrdSources.row49],.surface⟩
theorem checked59:cell59.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell60:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,6,some 9,385979,[],.surface⟩
theorem checked60:cell60.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell61:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,3,some 5,385979,[],.surface⟩
theorem checked61:cell61.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell62:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,1,some 2,385979,[],.surface⟩
theorem checked62:cell62.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell63:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,0,some 0,385979,[],.ambient⟩
theorem checked63:cell63.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell64:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.marked⟩
theorem checked64:cell64.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell65:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.marked⟩
theorem checked65:cell65.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell66:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.marked⟩
theorem checked66:cell66.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell67:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.marked⟩
theorem checked67:cell67.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell68:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.marked⟩
theorem checked68:cell68.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell69:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94,Checkpoint.EarlyJoinOrdSources.row95],.marked⟩
theorem checked69:cell69.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell70:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked70:cell70.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell71:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked71:cell71.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell72:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked72:cell72.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell73:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked73:cell73.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell74:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked74:cell74.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell75:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked75:cell75.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell76:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked76:cell76.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell77:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked77:cell77.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell78:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked78:cell78.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell79:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked79:cell79.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell80:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.marked⟩
theorem checked80:cell80.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell81:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked81:cell81.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell82:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked82:cell82.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell83:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked83:cell83.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell84:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,0,some 0,514639,[],.ambient⟩
theorem checked84:cell84.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell85:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.marked⟩
theorem checked85:cell85.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell86:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.marked⟩
theorem checked86:cell86.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell87:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.marked⟩
theorem checked87:cell87.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell88:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked88:cell88.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell89:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1025,some 1536,643299,[Checkpoint.EarlyJoinOrdSources.row116],.marked⟩
theorem checked89:cell89.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell90:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked90:cell90.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell91:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked91:cell91.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell92:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked92:cell92.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell93:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked93:cell93.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell94:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked94:cell94.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell95:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked95:cell95.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell96:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked96:cell96.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell97:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked97:cell97.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell98:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked98:cell98.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell99:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked99:cell99.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell100:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked100:cell100.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell101:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.marked⟩
theorem checked101:cell101.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell102:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked102:cell102.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell103:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked103:cell103.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell104:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,0,some 0,643299,[],.ambient⟩
theorem checked104:cell104.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell105:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1025,some 1536,771959,[Checkpoint.EarlyJoinOrdSources.row135],.marked⟩
theorem checked105:cell105.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell106:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,513,some 1024,771959,[Checkpoint.EarlyJoinOrdSources.row134],.marked⟩
theorem checked106:cell106.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell107:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,257,some 512,771959,[Checkpoint.EarlyJoinOrdSources.row133],.marked⟩
theorem checked107:cell107.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell108:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,161,some 256,771959,[Checkpoint.EarlyJoinOrdSources.row132],.marked⟩
theorem checked108:cell108.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell109:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,97,some 160,771959,[Checkpoint.EarlyJoinOrdSources.row131],.marked⟩
theorem checked109:cell109.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell110:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,65,some 96,771959,[Checkpoint.EarlyJoinOrdSources.row130],.marked⟩
theorem checked110:cell110.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell111:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,48,some 64,771959,[Checkpoint.EarlyJoinOrdSources.row129],.marked⟩
theorem checked111:cell111.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell112:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,36,some 47,771959,[Checkpoint.EarlyJoinOrdSources.row128],.marked⟩
theorem checked112:cell112.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell113:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,27,some 35,771959,[Checkpoint.EarlyJoinOrdSources.row127],.marked⟩
theorem checked113:cell113.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell114:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,21,some 26,771959,[Checkpoint.EarlyJoinOrdSources.row126],.marked⟩
theorem checked114:cell114.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell115:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,15,some 20,771959,[Checkpoint.EarlyJoinOrdSources.row125],.marked⟩
theorem checked115:cell115.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell116:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,10,some 14,771959,[Checkpoint.EarlyJoinOrdSources.row124],.marked⟩
theorem checked116:cell116.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell117:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,6,some 9,771959,[Checkpoint.EarlyJoinOrdSources.row123],.marked⟩
theorem checked117:cell117.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell118:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,3,some 5,771959,[Checkpoint.EarlyJoinOrdSources.row122],.surface⟩
theorem checked118:cell118.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell119:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1,some 2,771959,[Checkpoint.EarlyJoinOrdSources.row121],.surface⟩
theorem checked119:cell119.check EarlyJoinOrdBooks.near 351:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdCells1. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell120:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,0,some 0,771959,[],.ambient⟩
theorem checked120:cell120.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell121:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked121:cell121.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell122:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked122:cell122.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell123:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked123:cell123.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell124:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked124:cell124.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell125:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked125:cell125.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell126:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked126:cell126.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell127:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked127:cell127.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell128:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.marked⟩
theorem checked128:cell128.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell129:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.marked⟩
theorem checked129:cell129.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell130:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked130:cell130.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell131:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.marked⟩
theorem checked131:cell131.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell132:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked132:cell132.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell133:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked133:cell133.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell134:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,27,some 35,128659,[],.affine⟩
theorem checked134:cell134.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell135:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,21,some 26,128659,[],.affine⟩
theorem checked135:cell135.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell136:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,15,some 20,128659,[],.affine⟩
theorem checked136:cell136.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell137:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,10,some 14,128659,[],.affine⟩
theorem checked137:cell137.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell138:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,6,some 9,128659,[],.affine⟩
theorem checked138:cell138.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell139:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,3,some 5,128659,[],.affine⟩
theorem checked139:cell139.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell140:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,1,some 2,128659,[],.affine⟩
theorem checked140:cell140.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell141:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,0,some 0,128659,[],.affine⟩
theorem checked141:cell141.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell142:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked142:cell142.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell143:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked143:cell143.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell144:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked144:cell144.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell145:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked145:cell145.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell146:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked146:cell146.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell147:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40,Checkpoint.EarlyJoinOrdSources.row41],.excluded⟩
theorem checked147:cell147.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell148:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.marked⟩
theorem checked148:cell148.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell149:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.marked⟩
theorem checked149:cell149.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell150:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked150:cell150.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell151:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked151:cell151.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell152:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked152:cell152.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell153:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked153:cell153.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell154:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked154:cell154.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell155:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,27,some 35,257319,[Checkpoint.EarlyJoinOrdSources.row15],(.node 8057572701842894 299354)⟩
theorem checked155:cell155.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell156:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,27,some 35,299354,[Checkpoint.EarlyJoinOrdSources.row47],.marked⟩
theorem checked156:cell156.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell157:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,21,some 26,257319,[],.surface⟩
theorem checked157:cell157.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell158:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,15,some 20,257319,[],.surface⟩
theorem checked158:cell158.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell159:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,10,some 14,257319,[],.surface⟩
theorem checked159:cell159.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell160:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,6,some 9,257319,[],.surface⟩
theorem checked160:cell160.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell161:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,3,some 5,257319,[],.surface⟩
theorem checked161:cell161.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell162:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,1,some 2,257319,[],.surface⟩
theorem checked162:cell162.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell163:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,0,some 0,257319,[],.ambient⟩
theorem checked163:cell163.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell164:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked164:cell164.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell165:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked165:cell165.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell166:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked166:cell166.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell167:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.excluded⟩
theorem checked167:cell167.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell168:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,2049,some 4096,385979,[Checkpoint.EarlyJoinOrdSources.row71],.marked⟩
theorem checked168:cell168.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell169:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,1025,some 2048,385979,[Checkpoint.EarlyJoinOrdSources.row69,Checkpoint.EarlyJoinOrdSources.row70],.marked⟩
theorem checked169:cell169.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell170:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,513,some 1024,385979,[Checkpoint.EarlyJoinOrdSources.row68],.marked⟩
theorem checked170:cell170.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell171:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,257,some 512,385979,[Checkpoint.EarlyJoinOrdSources.row66,Checkpoint.EarlyJoinOrdSources.row67],.marked⟩
theorem checked171:cell171.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell172:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,161,some 256,385979,[Checkpoint.EarlyJoinOrdSources.row65],.marked⟩
theorem checked172:cell172.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell173:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,97,some 160,385979,[Checkpoint.EarlyJoinOrdSources.row64],.marked⟩
theorem checked173:cell173.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell174:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,65,some 96,385979,[Checkpoint.EarlyJoinOrdSources.row62],.marked⟩
theorem checked174:cell174.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell175:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,48,some 64,385979,[Checkpoint.EarlyJoinOrdSources.row60],.marked⟩
theorem checked175:cell175.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell176:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,36,some 47,385979,[Checkpoint.EarlyJoinOrdSources.row58],.marked⟩
theorem checked176:cell176.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell177:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,27,some 35,385979,[Checkpoint.EarlyJoinOrdSources.row56],.marked⟩
theorem checked177:cell177.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell178:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,21,some 26,385979,[Checkpoint.EarlyJoinOrdSources.row54],.marked⟩
theorem checked178:cell178.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell179:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,18,some 20,385979,[Checkpoint.EarlyJoinOrdSources.row53],.marked⟩
theorem checked179:cell179.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell180:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,17,some 17,385979,[Checkpoint.EarlyJoinOrdSources.row52],.surface⟩
theorem checked180:cell180.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell181:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,15,some 16,385979,[Checkpoint.EarlyJoinOrdSources.row51],.surface⟩
theorem checked181:cell181.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell182:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,13,some 14,385979,[Checkpoint.EarlyJoinOrdSources.row50],.surface⟩
theorem checked182:cell182.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell183:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,10,some 12,385979,[Checkpoint.EarlyJoinOrdSources.row49],.surface⟩
theorem checked183:cell183.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell184:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,6,some 9,385979,[],.surface⟩
theorem checked184:cell184.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell185:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,3,some 5,385979,[],.surface⟩
theorem checked185:cell185.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell186:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,1,some 2,385979,[],.surface⟩
theorem checked186:cell186.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell187:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,0,some 0,385979,[],.ambient⟩
theorem checked187:cell187.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell188:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.marked⟩
theorem checked188:cell188.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell189:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.marked⟩
theorem checked189:cell189.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell190:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.marked⟩
theorem checked190:cell190.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell191:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.marked⟩
theorem checked191:cell191.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell192:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.marked⟩
theorem checked192:cell192.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell193:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94,Checkpoint.EarlyJoinOrdSources.row95],.marked⟩
theorem checked193:cell193.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell194:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row92,Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked194:cell194.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell195:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked195:cell195.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell196:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked196:cell196.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell197:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked197:cell197.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell198:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked198:cell198.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell199:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked199:cell199.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell200:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked200:cell200.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell201:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked201:cell201.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell202:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked202:cell202.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell203:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked203:cell203.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell204:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.marked⟩
theorem checked204:cell204.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell205:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked205:cell205.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell206:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked206:cell206.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell207:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked207:cell207.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell208:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,0,some 0,514639,[],.ambient⟩
theorem checked208:cell208.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell209:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.marked⟩
theorem checked209:cell209.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell210:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.marked⟩
theorem checked210:cell210.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell211:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.marked⟩
theorem checked211:cell211.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell212:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked212:cell212.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell213:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked213:cell213.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell214:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked214:cell214.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell215:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked215:cell215.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell216:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked216:cell216.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell217:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked217:cell217.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell218:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked218:cell218.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell219:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked219:cell219.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell220:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked220:cell220.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell221:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked221:cell221.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell222:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked222:cell222.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell223:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked223:cell223.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell224:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.marked⟩
theorem checked224:cell224.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell225:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked225:cell225.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell226:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked226:cell226.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell227:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,0,some 0,643299,[],.ambient⟩
theorem checked227:cell227.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell228:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,513,some 1024,771959,[Checkpoint.EarlyJoinOrdSources.row134],.marked⟩
theorem checked228:cell228.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell229:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,257,some 512,771959,[Checkpoint.EarlyJoinOrdSources.row133],.marked⟩
theorem checked229:cell229.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell230:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,161,some 256,771959,[Checkpoint.EarlyJoinOrdSources.row132],.marked⟩
theorem checked230:cell230.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell231:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,97,some 160,771959,[Checkpoint.EarlyJoinOrdSources.row131],.marked⟩
theorem checked231:cell231.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell232:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,65,some 96,771959,[Checkpoint.EarlyJoinOrdSources.row130],.marked⟩
theorem checked232:cell232.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell233:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,48,some 64,771959,[Checkpoint.EarlyJoinOrdSources.row129],.marked⟩
theorem checked233:cell233.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell234:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,36,some 47,771959,[Checkpoint.EarlyJoinOrdSources.row128],.marked⟩
theorem checked234:cell234.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell235:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,27,some 35,771959,[Checkpoint.EarlyJoinOrdSources.row127],.marked⟩
theorem checked235:cell235.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell236:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,21,some 26,771959,[Checkpoint.EarlyJoinOrdSources.row126],.marked⟩
theorem checked236:cell236.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell237:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,15,some 20,771959,[Checkpoint.EarlyJoinOrdSources.row125],.marked⟩
theorem checked237:cell237.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell238:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,10,some 14,771959,[Checkpoint.EarlyJoinOrdSources.row124],.marked⟩
theorem checked238:cell238.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell239:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,6,some 9,771959,[Checkpoint.EarlyJoinOrdSources.row123],.marked⟩
theorem checked239:cell239.check EarlyJoinOrdBooks.near 351:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdCells2. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell240:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,3,some 5,771959,[Checkpoint.EarlyJoinOrdSources.row122],.surface⟩
theorem checked240:cell240.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell241:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,1,some 2,771959,[Checkpoint.EarlyJoinOrdSources.row121],.surface⟩
theorem checked241:cell241.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell242:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,0,some 0,771959,[],.ambient⟩
theorem checked242:cell242.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell243:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked243:cell243.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell244:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked244:cell244.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell245:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked245:cell245.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell246:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked246:cell246.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell247:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked247:cell247.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell248:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked248:cell248.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell249:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked249:cell249.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell250:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.excluded⟩
theorem checked250:cell250.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell251:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.marked⟩
theorem checked251:cell251.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell252:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked252:cell252.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell253:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.affine⟩
theorem checked253:cell253.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell254:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked254:cell254.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell255:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked255:cell255.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell256:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,27,some 35,128659,[],.affine⟩
theorem checked256:cell256.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell257:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,21,some 26,128659,[],.affine⟩
theorem checked257:cell257.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell258:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,15,some 20,128659,[],.affine⟩
theorem checked258:cell258.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell259:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,10,some 14,128659,[],.affine⟩
theorem checked259:cell259.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell260:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,6,some 9,128659,[],.affine⟩
theorem checked260:cell260.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell261:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,3,some 5,128659,[],.affine⟩
theorem checked261:cell261.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell262:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,1,some 2,128659,[],.affine⟩
theorem checked262:cell262.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell263:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,0,some 0,128659,[],.affine⟩
theorem checked263:cell263.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell264:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked264:cell264.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell265:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked265:cell265.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell266:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked266:cell266.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell267:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked267:cell267.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell268:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked268:cell268.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell269:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40,Checkpoint.EarlyJoinOrdSources.row41],.excluded⟩
theorem checked269:cell269.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell270:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.excluded⟩
theorem checked270:cell270.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell271:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.marked⟩
theorem checked271:cell271.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell272:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked272:cell272.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell273:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked273:cell273.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell274:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked274:cell274.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell275:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked275:cell275.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell276:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked276:cell276.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell277:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,27,some 35,257319,[Checkpoint.EarlyJoinOrdSources.row15],(.node 8057572701842894 299354)⟩
theorem checked277:cell277.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell278:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,27,some 35,299354,[Checkpoint.EarlyJoinOrdSources.row47],.surface⟩
theorem checked278:cell278.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell279:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,21,some 26,257319,[],.surface⟩
theorem checked279:cell279.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell280:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,15,some 20,257319,[],.surface⟩
theorem checked280:cell280.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell281:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,10,some 14,257319,[],.surface⟩
theorem checked281:cell281.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell282:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,6,some 9,257319,[],.surface⟩
theorem checked282:cell282.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell283:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,3,some 5,257319,[],.surface⟩
theorem checked283:cell283.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell284:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,1,some 2,257319,[],.surface⟩
theorem checked284:cell284.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell285:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,0,some 0,257319,[],.ambient⟩
theorem checked285:cell285.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell286:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked286:cell286.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell287:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked287:cell287.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell288:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked288:cell288.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell289:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.excluded⟩
theorem checked289:cell289.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell290:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,2049,some 4096,385979,[Checkpoint.EarlyJoinOrdSources.row71],.excluded⟩
theorem checked290:cell290.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell291:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,1025,some 2048,385979,[Checkpoint.EarlyJoinOrdSources.row69,Checkpoint.EarlyJoinOrdSources.row70],.excluded⟩
theorem checked291:cell291.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell292:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,513,some 1024,385979,[Checkpoint.EarlyJoinOrdSources.row68],.marked⟩
theorem checked292:cell292.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell293:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,257,some 512,385979,[Checkpoint.EarlyJoinOrdSources.row66,Checkpoint.EarlyJoinOrdSources.row67],.marked⟩
theorem checked293:cell293.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell294:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,161,some 256,385979,[Checkpoint.EarlyJoinOrdSources.row65],.marked⟩
theorem checked294:cell294.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell295:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,97,some 160,385979,[Checkpoint.EarlyJoinOrdSources.row64],.marked⟩
theorem checked295:cell295.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell296:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,65,some 96,385979,[Checkpoint.EarlyJoinOrdSources.row62],.marked⟩
theorem checked296:cell296.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell297:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,48,some 64,385979,[Checkpoint.EarlyJoinOrdSources.row60],.marked⟩
theorem checked297:cell297.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell298:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,36,some 47,385979,[Checkpoint.EarlyJoinOrdSources.row58],.marked⟩
theorem checked298:cell298.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell299:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,27,some 35,385979,[Checkpoint.EarlyJoinOrdSources.row56],.marked⟩
theorem checked299:cell299.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell300:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,21,some 26,385979,[Checkpoint.EarlyJoinOrdSources.row54],.marked⟩
theorem checked300:cell300.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell301:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,18,some 20,385979,[Checkpoint.EarlyJoinOrdSources.row53],.surface⟩
theorem checked301:cell301.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell302:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,17,some 17,385979,[Checkpoint.EarlyJoinOrdSources.row52],.surface⟩
theorem checked302:cell302.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell303:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,15,some 16,385979,[Checkpoint.EarlyJoinOrdSources.row51],.surface⟩
theorem checked303:cell303.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell304:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,10,some 14,385979,[],.surface⟩
theorem checked304:cell304.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell305:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,6,some 9,385979,[],.surface⟩
theorem checked305:cell305.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell306:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,3,some 5,385979,[],.surface⟩
theorem checked306:cell306.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell307:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,1,some 2,385979,[],.surface⟩
theorem checked307:cell307.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell308:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,0,some 0,385979,[],.ambient⟩
theorem checked308:cell308.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell309:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.excluded⟩
theorem checked309:cell309.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell310:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.excluded⟩
theorem checked310:cell310.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell311:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.excluded⟩
theorem checked311:cell311.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell312:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.excluded⟩
theorem checked312:cell312.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell313:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.excluded⟩
theorem checked313:cell313.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell314:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94,Checkpoint.EarlyJoinOrdSources.row95],.marked⟩
theorem checked314:cell314.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell315:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row92,Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked315:cell315.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell316:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked316:cell316.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell317:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked317:cell317.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell318:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked318:cell318.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell319:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked319:cell319.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell320:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked320:cell320.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell321:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked321:cell321.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell322:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked322:cell322.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell323:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked323:cell323.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell324:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked324:cell324.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell325:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.surface⟩
theorem checked325:cell325.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell326:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked326:cell326.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell327:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked327:cell327.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell328:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked328:cell328.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell329:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,0,some 0,514639,[],.ambient⟩
theorem checked329:cell329.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell330:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.excluded⟩
theorem checked330:cell330.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell331:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.excluded⟩
theorem checked331:cell331.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell332:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.excluded⟩
theorem checked332:cell332.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell333:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked333:cell333.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell334:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row114,Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked334:cell334.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell335:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked335:cell335.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell336:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked336:cell336.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell337:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked337:cell337.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell338:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked338:cell338.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell339:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked339:cell339.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell340:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked340:cell340.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell341:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked341:cell341.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell342:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked342:cell342.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell343:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked343:cell343.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell344:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked344:cell344.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell345:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.surface⟩
theorem checked345:cell345.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell346:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked346:cell346.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell347:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked347:cell347.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell348:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,0,some 0,643299,[],.ambient⟩
theorem checked348:cell348.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell349:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked349:cell349.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell350:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked350:cell350.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell351:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked351:cell351.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell352:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked352:cell352.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell353:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked353:cell353.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell354:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked354:cell354.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell355:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked355:cell355.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell356:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.excluded⟩
theorem checked356:cell356.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell357:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.excluded⟩
theorem checked357:cell357.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell358:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked358:cell358.check EarlyJoinOrdBooks.near 351:=by decide +kernel
def cell359:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.affine⟩
theorem checked359:cell359.check EarlyJoinOrdBooks.near 351:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdCells6. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell1402:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,3,some 5,257319,[],.surface⟩
theorem checked1402:cell1402.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1403:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,1,some 2,257319,[],.surface⟩
theorem checked1403:cell1403.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1404:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,2,0,some 0,257319,[],.ambient⟩
theorem checked1404:cell1404.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1405:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked1405:cell1405.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1406:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked1406:cell1406.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1407:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked1407:cell1407.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1408:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.marked⟩
theorem checked1408:cell1408.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1409:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,2049,some 4096,385979,[Checkpoint.EarlyJoinOrdSources.row71],.marked⟩
theorem checked1409:cell1409.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1410:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,1025,some 2048,385979,[Checkpoint.EarlyJoinOrdSources.row69],.marked⟩
theorem checked1410:cell1410.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1411:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,513,some 1024,385979,[Checkpoint.EarlyJoinOrdSources.row68],.marked⟩
theorem checked1411:cell1411.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1412:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,257,some 512,385979,[Checkpoint.EarlyJoinOrdSources.row67],.marked⟩
theorem checked1412:cell1412.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1413:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,161,some 256,385979,[Checkpoint.EarlyJoinOrdSources.row65],.marked⟩
theorem checked1413:cell1413.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1414:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,97,some 160,385979,[Checkpoint.EarlyJoinOrdSources.row64],.marked⟩
theorem checked1414:cell1414.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1415:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,65,some 96,385979,[Checkpoint.EarlyJoinOrdSources.row62],.marked⟩
theorem checked1415:cell1415.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1416:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,48,some 64,385979,[Checkpoint.EarlyJoinOrdSources.row60],.marked⟩
theorem checked1416:cell1416.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1417:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,36,some 47,385979,[Checkpoint.EarlyJoinOrdSources.row58],.marked⟩
theorem checked1417:cell1417.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1418:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,27,some 35,385979,[Checkpoint.EarlyJoinOrdSources.row56],.marked⟩
theorem checked1418:cell1418.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1419:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,21,some 26,385979,[Checkpoint.EarlyJoinOrdSources.row54],.marked⟩
theorem checked1419:cell1419.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1420:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,15,some 20,385979,[],.marked⟩
theorem checked1420:cell1420.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1421:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,13,some 14,385979,[],.surface⟩
theorem checked1421:cell1421.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1422:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,10,some 12,385979,[],.surface⟩
theorem checked1422:cell1422.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1423:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,6,some 9,385979,[],.surface⟩
theorem checked1423:cell1423.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1424:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,3,some 5,385979,[],.surface⟩
theorem checked1424:cell1424.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1425:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,1,some 2,385979,[],.surface⟩
theorem checked1425:cell1425.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1426:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,3,0,some 0,385979,[],.ambient⟩
theorem checked1426:cell1426.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1427:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.marked⟩
theorem checked1427:cell1427.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1428:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.marked⟩
theorem checked1428:cell1428.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1429:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.marked⟩
theorem checked1429:cell1429.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1430:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.marked⟩
theorem checked1430:cell1430.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1431:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.marked⟩
theorem checked1431:cell1431.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1432:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94],.marked⟩
theorem checked1432:cell1432.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1433:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked1433:cell1433.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1434:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked1434:cell1434.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1435:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked1435:cell1435.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1436:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked1436:cell1436.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1437:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked1437:cell1437.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1438:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked1438:cell1438.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1439:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked1439:cell1439.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1440:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked1440:cell1440.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1441:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked1441:cell1441.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1442:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked1442:cell1442.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1443:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.marked⟩
theorem checked1443:cell1443.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1444:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked1444:cell1444.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1445:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked1445:cell1445.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1446:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked1446:cell1446.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1447:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,0,some 0,514639,[],.ambient⟩
theorem checked1447:cell1447.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1448:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.marked⟩
theorem checked1448:cell1448.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1449:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.marked⟩
theorem checked1449:cell1449.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1450:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.marked⟩
theorem checked1450:cell1450.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1451:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked1451:cell1451.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1452:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,2049,some 4096,643299,[],.marked⟩
theorem checked1452:cell1452.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1453:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1537,some 2048,643299,[],.marked⟩
theorem checked1453:cell1453.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1454:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1025,some 1536,643299,[Checkpoint.EarlyJoinOrdSources.row116],.marked⟩
theorem checked1454:cell1454.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1455:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked1455:cell1455.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1456:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked1456:cell1456.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1457:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked1457:cell1457.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1458:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked1458:cell1458.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1459:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked1459:cell1459.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1460:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked1460:cell1460.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1461:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked1461:cell1461.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1462:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked1462:cell1462.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1463:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked1463:cell1463.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1464:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked1464:cell1464.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1465:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked1465:cell1465.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1466:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.marked⟩
theorem checked1466:cell1466.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1467:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked1467:cell1467.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1468:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked1468:cell1468.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1469:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,0,some 0,643299,[],.ambient⟩
theorem checked1469:cell1469.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1470:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,32769,none,771959,[],.marked⟩
theorem checked1470:cell1470.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1471:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,16385,some 32768,771959,[],.marked⟩
theorem checked1471:cell1471.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1472:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,8193,some 16384,771959,[],.marked⟩
theorem checked1472:cell1472.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1473:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,4097,some 8192,771959,[],.marked⟩
theorem checked1473:cell1473.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1474:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,2049,some 4096,771959,[],.marked⟩
theorem checked1474:cell1474.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1475:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1537,some 2048,771959,[],.marked⟩
theorem checked1475:cell1475.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1476:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1025,some 1536,771959,[Checkpoint.EarlyJoinOrdSources.row135],.marked⟩
theorem checked1476:cell1476.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1477:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,513,some 1024,771959,[Checkpoint.EarlyJoinOrdSources.row134],.marked⟩
theorem checked1477:cell1477.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1478:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,257,some 512,771959,[Checkpoint.EarlyJoinOrdSources.row133],.marked⟩
theorem checked1478:cell1478.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1479:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,161,some 256,771959,[Checkpoint.EarlyJoinOrdSources.row132],.marked⟩
theorem checked1479:cell1479.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1480:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,97,some 160,771959,[Checkpoint.EarlyJoinOrdSources.row131],.marked⟩
theorem checked1480:cell1480.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1481:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,65,some 96,771959,[Checkpoint.EarlyJoinOrdSources.row130],.marked⟩
theorem checked1481:cell1481.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1482:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,48,some 64,771959,[Checkpoint.EarlyJoinOrdSources.row129],.marked⟩
theorem checked1482:cell1482.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1483:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,36,some 47,771959,[Checkpoint.EarlyJoinOrdSources.row128],.marked⟩
theorem checked1483:cell1483.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1484:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,27,some 35,771959,[Checkpoint.EarlyJoinOrdSources.row127],.marked⟩
theorem checked1484:cell1484.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1485:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,21,some 26,771959,[Checkpoint.EarlyJoinOrdSources.row126],.marked⟩
theorem checked1485:cell1485.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1486:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,15,some 20,771959,[Checkpoint.EarlyJoinOrdSources.row125],.marked⟩
theorem checked1486:cell1486.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1487:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,10,some 14,771959,[Checkpoint.EarlyJoinOrdSources.row124],.marked⟩
theorem checked1487:cell1487.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1488:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,6,some 9,771959,[Checkpoint.EarlyJoinOrdSources.row123],.marked⟩
theorem checked1488:cell1488.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1489:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,3,some 5,771959,[Checkpoint.EarlyJoinOrdSources.row122],.surface⟩
theorem checked1489:cell1489.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1490:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1,some 2,771959,[Checkpoint.EarlyJoinOrdSources.row121],.surface⟩
theorem checked1490:cell1490.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1491:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,0,some 0,771959,[],.ambient⟩
theorem checked1491:cell1491.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1492:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked1492:cell1492.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1493:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked1493:cell1493.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1494:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked1494:cell1494.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1495:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked1495:cell1495.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1496:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked1496:cell1496.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1497:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked1497:cell1497.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1498:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked1498:cell1498.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1499:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.marked⟩
theorem checked1499:cell1499.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1500:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.marked⟩
theorem checked1500:cell1500.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1501:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked1501:cell1501.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1502:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.marked⟩
theorem checked1502:cell1502.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1503:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked1503:cell1503.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1504:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked1504:cell1504.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1505:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,27,some 35,128659,[],.affine⟩
theorem checked1505:cell1505.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1506:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,21,some 26,128659,[],.affine⟩
theorem checked1506:cell1506.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1507:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,15,some 20,128659,[],.affine⟩
theorem checked1507:cell1507.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1508:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,10,some 14,128659,[],.affine⟩
theorem checked1508:cell1508.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1509:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,6,some 9,128659,[],.affine⟩
theorem checked1509:cell1509.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1510:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,3,some 5,128659,[],.affine⟩
theorem checked1510:cell1510.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1511:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,1,some 2,128659,[],.affine⟩
theorem checked1511:cell1511.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1512:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,0,some 0,128659,[],.affine⟩
theorem checked1512:cell1512.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1513:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked1513:cell1513.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1514:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked1514:cell1514.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1515:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked1515:cell1515.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1516:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked1516:cell1516.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1517:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked1517:cell1517.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1518:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40],.excluded⟩
theorem checked1518:cell1518.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1519:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.marked⟩
theorem checked1519:cell1519.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1520:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.marked⟩
theorem checked1520:cell1520.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1521:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked1521:cell1521.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdCells7. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell1522:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked1522:cell1522.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1523:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked1523:cell1523.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1524:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked1524:cell1524.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1525:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked1525:cell1525.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1526:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,27,some 35,257319,[Checkpoint.EarlyJoinOrdSources.row15],.marked⟩
theorem checked1526:cell1526.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1527:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,21,some 26,257319,[],.surface⟩
theorem checked1527:cell1527.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1528:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,15,some 20,257319,[],.surface⟩
theorem checked1528:cell1528.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1529:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,10,some 14,257319,[],.surface⟩
theorem checked1529:cell1529.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1530:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,6,some 9,257319,[],.surface⟩
theorem checked1530:cell1530.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1531:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,3,some 5,257319,[],.surface⟩
theorem checked1531:cell1531.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1532:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,1,some 2,257319,[],.surface⟩
theorem checked1532:cell1532.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1533:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,0,some 0,257319,[],.ambient⟩
theorem checked1533:cell1533.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1534:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked1534:cell1534.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1535:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked1535:cell1535.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1536:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked1536:cell1536.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1537:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.excluded⟩
theorem checked1537:cell1537.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1538:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,2049,some 4096,385979,[Checkpoint.EarlyJoinOrdSources.row71],.marked⟩
theorem checked1538:cell1538.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1539:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,1025,some 2048,385979,[Checkpoint.EarlyJoinOrdSources.row69],.marked⟩
theorem checked1539:cell1539.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1540:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,513,some 1024,385979,[Checkpoint.EarlyJoinOrdSources.row68],.marked⟩
theorem checked1540:cell1540.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1541:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,257,some 512,385979,[Checkpoint.EarlyJoinOrdSources.row66,Checkpoint.EarlyJoinOrdSources.row67],.marked⟩
theorem checked1541:cell1541.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1542:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,161,some 256,385979,[Checkpoint.EarlyJoinOrdSources.row65],.marked⟩
theorem checked1542:cell1542.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1543:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,97,some 160,385979,[Checkpoint.EarlyJoinOrdSources.row64],.marked⟩
theorem checked1543:cell1543.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1544:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,65,some 96,385979,[Checkpoint.EarlyJoinOrdSources.row62],.marked⟩
theorem checked1544:cell1544.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1545:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,48,some 64,385979,[Checkpoint.EarlyJoinOrdSources.row60],.marked⟩
theorem checked1545:cell1545.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1546:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,36,some 47,385979,[Checkpoint.EarlyJoinOrdSources.row58],.marked⟩
theorem checked1546:cell1546.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1547:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,27,some 35,385979,[Checkpoint.EarlyJoinOrdSources.row56],.marked⟩
theorem checked1547:cell1547.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1548:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,21,some 26,385979,[Checkpoint.EarlyJoinOrdSources.row54],.marked⟩
theorem checked1548:cell1548.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1549:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,18,some 20,385979,[Checkpoint.EarlyJoinOrdSources.row53],.marked⟩
theorem checked1549:cell1549.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1550:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,17,some 17,385979,[Checkpoint.EarlyJoinOrdSources.row52],.surface⟩
theorem checked1550:cell1550.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1551:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,15,some 16,385979,[],.surface⟩
theorem checked1551:cell1551.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1552:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,13,some 14,385979,[],.surface⟩
theorem checked1552:cell1552.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1553:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,10,some 12,385979,[],.surface⟩
theorem checked1553:cell1553.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1554:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,6,some 9,385979,[],.surface⟩
theorem checked1554:cell1554.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1555:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,3,some 5,385979,[],.surface⟩
theorem checked1555:cell1555.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1556:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,1,some 2,385979,[],.surface⟩
theorem checked1556:cell1556.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1557:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,0,some 0,385979,[],.ambient⟩
theorem checked1557:cell1557.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1558:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.marked⟩
theorem checked1558:cell1558.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1559:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.marked⟩
theorem checked1559:cell1559.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1560:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.marked⟩
theorem checked1560:cell1560.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1561:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.marked⟩
theorem checked1561:cell1561.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1562:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.marked⟩
theorem checked1562:cell1562.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1563:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94],.marked⟩
theorem checked1563:cell1563.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1564:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row92,Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked1564:cell1564.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1565:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked1565:cell1565.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1566:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked1566:cell1566.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1567:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked1567:cell1567.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1568:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked1568:cell1568.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1569:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked1569:cell1569.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1570:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked1570:cell1570.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1571:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked1571:cell1571.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1572:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked1572:cell1572.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1573:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked1573:cell1573.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1574:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.marked⟩
theorem checked1574:cell1574.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1575:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked1575:cell1575.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1576:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked1576:cell1576.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1577:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked1577:cell1577.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1578:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,0,some 0,514639,[],.ambient⟩
theorem checked1578:cell1578.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1579:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.marked⟩
theorem checked1579:cell1579.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1580:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.marked⟩
theorem checked1580:cell1580.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1581:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.marked⟩
theorem checked1581:cell1581.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1582:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked1582:cell1582.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1583:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,2049,some 4096,643299,[],.marked⟩
theorem checked1583:cell1583.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1584:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,1025,some 2048,643299,[],.marked⟩
theorem checked1584:cell1584.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1585:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked1585:cell1585.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1586:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked1586:cell1586.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1587:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked1587:cell1587.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1588:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked1588:cell1588.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1589:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked1589:cell1589.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1590:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked1590:cell1590.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1591:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked1591:cell1591.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1592:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked1592:cell1592.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1593:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked1593:cell1593.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1594:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked1594:cell1594.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1595:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked1595:cell1595.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1596:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.marked⟩
theorem checked1596:cell1596.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1597:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked1597:cell1597.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1598:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked1598:cell1598.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1599:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,0,some 0,643299,[],.ambient⟩
theorem checked1599:cell1599.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1600:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,32769,none,771959,[],.marked⟩
theorem checked1600:cell1600.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1601:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,16385,some 32768,771959,[],.marked⟩
theorem checked1601:cell1601.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1602:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,8193,some 16384,771959,[],.marked⟩
theorem checked1602:cell1602.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1603:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,4097,some 8192,771959,[],.marked⟩
theorem checked1603:cell1603.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1604:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,2049,some 4096,771959,[],.marked⟩
theorem checked1604:cell1604.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1605:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,1025,some 2048,771959,[],.marked⟩
theorem checked1605:cell1605.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1606:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,513,some 1024,771959,[Checkpoint.EarlyJoinOrdSources.row134],.marked⟩
theorem checked1606:cell1606.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1607:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,257,some 512,771959,[Checkpoint.EarlyJoinOrdSources.row133],.marked⟩
theorem checked1607:cell1607.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1608:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,161,some 256,771959,[Checkpoint.EarlyJoinOrdSources.row132],.marked⟩
theorem checked1608:cell1608.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1609:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,97,some 160,771959,[Checkpoint.EarlyJoinOrdSources.row131],.marked⟩
theorem checked1609:cell1609.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1610:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,65,some 96,771959,[Checkpoint.EarlyJoinOrdSources.row130],.marked⟩
theorem checked1610:cell1610.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1611:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,48,some 64,771959,[Checkpoint.EarlyJoinOrdSources.row129],.marked⟩
theorem checked1611:cell1611.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1612:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,36,some 47,771959,[Checkpoint.EarlyJoinOrdSources.row128],.marked⟩
theorem checked1612:cell1612.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1613:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,27,some 35,771959,[Checkpoint.EarlyJoinOrdSources.row127],.marked⟩
theorem checked1613:cell1613.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1614:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,21,some 26,771959,[Checkpoint.EarlyJoinOrdSources.row126],.marked⟩
theorem checked1614:cell1614.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1615:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,15,some 20,771959,[Checkpoint.EarlyJoinOrdSources.row125],.marked⟩
theorem checked1615:cell1615.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1616:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,10,some 14,771959,[Checkpoint.EarlyJoinOrdSources.row124],.marked⟩
theorem checked1616:cell1616.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1617:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,6,some 9,771959,[Checkpoint.EarlyJoinOrdSources.row123],.marked⟩
theorem checked1617:cell1617.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1618:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,3,some 5,771959,[Checkpoint.EarlyJoinOrdSources.row122],.surface⟩
theorem checked1618:cell1618.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1619:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,1,some 2,771959,[Checkpoint.EarlyJoinOrdSources.row121],.surface⟩
theorem checked1619:cell1619.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1620:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,0,some 0,771959,[],.ambient⟩
theorem checked1620:cell1620.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1621:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked1621:cell1621.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1622:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked1622:cell1622.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1623:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked1623:cell1623.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1624:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked1624:cell1624.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1625:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked1625:cell1625.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1626:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked1626:cell1626.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1627:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked1627:cell1627.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1628:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.excluded⟩
theorem checked1628:cell1628.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1629:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.marked⟩
theorem checked1629:cell1629.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1630:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked1630:cell1630.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1631:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.affine⟩
theorem checked1631:cell1631.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1632:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked1632:cell1632.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1633:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked1633:cell1633.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1634:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,27,some 35,128659,[],.affine⟩
theorem checked1634:cell1634.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1635:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,21,some 26,128659,[],.affine⟩
theorem checked1635:cell1635.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1636:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,15,some 20,128659,[],.affine⟩
theorem checked1636:cell1636.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1637:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,10,some 14,128659,[],.affine⟩
theorem checked1637:cell1637.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1638:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,6,some 9,128659,[],.affine⟩
theorem checked1638:cell1638.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1639:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,3,some 5,128659,[],.affine⟩
theorem checked1639:cell1639.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1640:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,1,some 2,128659,[],.affine⟩
theorem checked1640:cell1640.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1641:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,0,some 0,128659,[],.affine⟩
theorem checked1641:cell1641.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdCells8. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell1642:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked1642:cell1642.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1643:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked1643:cell1643.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1644:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked1644:cell1644.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1645:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked1645:cell1645.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1646:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked1646:cell1646.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1647:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40],.excluded⟩
theorem checked1647:cell1647.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1648:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.excluded⟩
theorem checked1648:cell1648.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1649:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.marked⟩
theorem checked1649:cell1649.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1650:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked1650:cell1650.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1651:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked1651:cell1651.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1652:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked1652:cell1652.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1653:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked1653:cell1653.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1654:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked1654:cell1654.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1655:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,27,some 35,257319,[Checkpoint.EarlyJoinOrdSources.row15],(.node 8057572701842894 299354)⟩
theorem checked1655:cell1655.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1656:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,27,some 35,299354,[Checkpoint.EarlyJoinOrdSources.row47],.surface⟩
theorem checked1656:cell1656.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1657:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,21,some 26,257319,[],.surface⟩
theorem checked1657:cell1657.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1658:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,15,some 20,257319,[],.surface⟩
theorem checked1658:cell1658.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1659:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,10,some 14,257319,[],.surface⟩
theorem checked1659:cell1659.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1660:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,6,some 9,257319,[],.surface⟩
theorem checked1660:cell1660.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1661:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,3,some 5,257319,[],.surface⟩
theorem checked1661:cell1661.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1662:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,1,some 2,257319,[],.surface⟩
theorem checked1662:cell1662.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1663:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,0,some 0,257319,[],.ambient⟩
theorem checked1663:cell1663.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1664:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked1664:cell1664.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1665:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked1665:cell1665.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1666:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked1666:cell1666.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1667:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.excluded⟩
theorem checked1667:cell1667.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1668:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,2049,some 4096,385979,[Checkpoint.EarlyJoinOrdSources.row71],.excluded⟩
theorem checked1668:cell1668.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1669:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,1025,some 2048,385979,[Checkpoint.EarlyJoinOrdSources.row69],.excluded⟩
theorem checked1669:cell1669.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1670:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,513,some 1024,385979,[Checkpoint.EarlyJoinOrdSources.row68],.marked⟩
theorem checked1670:cell1670.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1671:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,257,some 512,385979,[Checkpoint.EarlyJoinOrdSources.row66,Checkpoint.EarlyJoinOrdSources.row67],.marked⟩
theorem checked1671:cell1671.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1672:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,161,some 256,385979,[Checkpoint.EarlyJoinOrdSources.row65],.marked⟩
theorem checked1672:cell1672.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1673:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,97,some 160,385979,[Checkpoint.EarlyJoinOrdSources.row64],.marked⟩
theorem checked1673:cell1673.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1674:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,65,some 96,385979,[Checkpoint.EarlyJoinOrdSources.row62],.marked⟩
theorem checked1674:cell1674.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1675:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,48,some 64,385979,[Checkpoint.EarlyJoinOrdSources.row60],.marked⟩
theorem checked1675:cell1675.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1676:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,36,some 47,385979,[Checkpoint.EarlyJoinOrdSources.row58],.marked⟩
theorem checked1676:cell1676.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1677:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,27,some 35,385979,[Checkpoint.EarlyJoinOrdSources.row56],.marked⟩
theorem checked1677:cell1677.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1678:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,21,some 26,385979,[Checkpoint.EarlyJoinOrdSources.row54],.marked⟩
theorem checked1678:cell1678.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1679:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,18,some 20,385979,[Checkpoint.EarlyJoinOrdSources.row53],.surface⟩
theorem checked1679:cell1679.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1680:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,17,some 17,385979,[Checkpoint.EarlyJoinOrdSources.row52],.surface⟩
theorem checked1680:cell1680.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1681:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,15,some 16,385979,[],.surface⟩
theorem checked1681:cell1681.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1682:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,10,some 14,385979,[],.surface⟩
theorem checked1682:cell1682.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1683:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,6,some 9,385979,[],.surface⟩
theorem checked1683:cell1683.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1684:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,3,some 5,385979,[],.surface⟩
theorem checked1684:cell1684.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1685:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,1,some 2,385979,[],.surface⟩
theorem checked1685:cell1685.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1686:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,0,some 0,385979,[],.ambient⟩
theorem checked1686:cell1686.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1687:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.excluded⟩
theorem checked1687:cell1687.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1688:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.excluded⟩
theorem checked1688:cell1688.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1689:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.excluded⟩
theorem checked1689:cell1689.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1690:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.excluded⟩
theorem checked1690:cell1690.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1691:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.excluded⟩
theorem checked1691:cell1691.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1692:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94],.marked⟩
theorem checked1692:cell1692.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1693:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row92,Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked1693:cell1693.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1694:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked1694:cell1694.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1695:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked1695:cell1695.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1696:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked1696:cell1696.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1697:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked1697:cell1697.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1698:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked1698:cell1698.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1699:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked1699:cell1699.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1700:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked1700:cell1700.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1701:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked1701:cell1701.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1702:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked1702:cell1702.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1703:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.surface⟩
theorem checked1703:cell1703.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1704:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked1704:cell1704.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1705:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked1705:cell1705.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1706:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked1706:cell1706.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1707:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,4,0,some 0,514639,[],.ambient⟩
theorem checked1707:cell1707.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1708:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.excluded⟩
theorem checked1708:cell1708.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1709:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.excluded⟩
theorem checked1709:cell1709.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1710:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.excluded⟩
theorem checked1710:cell1710.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1711:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked1711:cell1711.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1712:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row114,Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked1712:cell1712.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1713:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked1713:cell1713.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1714:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked1714:cell1714.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1715:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked1715:cell1715.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1716:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked1716:cell1716.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1717:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked1717:cell1717.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1718:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked1718:cell1718.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1719:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked1719:cell1719.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1720:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked1720:cell1720.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1721:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked1721:cell1721.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1722:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked1722:cell1722.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1723:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.surface⟩
theorem checked1723:cell1723.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1724:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked1724:cell1724.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1725:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked1725:cell1725.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1726:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,5,0,some 0,643299,[],.ambient⟩
theorem checked1726:cell1726.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1727:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked1727:cell1727.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1728:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked1728:cell1728.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1729:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked1729:cell1729.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1730:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked1730:cell1730.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1731:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked1731:cell1731.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1732:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked1732:cell1732.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1733:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked1733:cell1733.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1734:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.excluded⟩
theorem checked1734:cell1734.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1735:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.excluded⟩
theorem checked1735:cell1735.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1736:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked1736:cell1736.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1737:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.affine⟩
theorem checked1737:cell1737.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1738:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked1738:cell1738.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1739:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked1739:cell1739.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1740:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,27,some 35,128659,[],.affine⟩
theorem checked1740:cell1740.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1741:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,21,some 26,128659,[],.affine⟩
theorem checked1741:cell1741.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1742:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,15,some 20,128659,[],.affine⟩
theorem checked1742:cell1742.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1743:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,10,some 14,128659,[],.affine⟩
theorem checked1743:cell1743.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1744:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,6,some 9,128659,[],.affine⟩
theorem checked1744:cell1744.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1745:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,3,some 5,128659,[],.affine⟩
theorem checked1745:cell1745.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1746:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,1,some 2,128659,[],.affine⟩
theorem checked1746:cell1746.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1747:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,1,0,some 0,128659,[],.affine⟩
theorem checked1747:cell1747.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1748:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked1748:cell1748.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1749:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked1749:cell1749.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1750:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked1750:cell1750.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1751:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked1751:cell1751.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1752:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked1752:cell1752.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1753:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40],.excluded⟩
theorem checked1753:cell1753.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1754:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.excluded⟩
theorem checked1754:cell1754.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1755:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.excluded⟩
theorem checked1755:cell1755.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1756:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked1756:cell1756.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1757:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row32,Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked1757:cell1757.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1758:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked1758:cell1758.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1759:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked1759:cell1759.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1760:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked1760:cell1760.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
def cell1761:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨28,32,9,2,27,some 35,257319,[Checkpoint.EarlyJoinOrdSources.row15],(.node 8057572701842894 299354)⟩
theorem checked1761:cell1761.check EarlyJoinOrdBooks.nearQuadratic19 336:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdCells12. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell2122:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.marked⟩
theorem checked2122:cell2122.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2123:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.marked⟩
theorem checked2123:cell2123.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2124:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.marked⟩
theorem checked2124:cell2124.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2125:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.marked⟩
theorem checked2125:cell2125.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2126:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.marked⟩
theorem checked2126:cell2126.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2127:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94],.marked⟩
theorem checked2127:cell2127.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2128:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked2128:cell2128.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2129:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked2129:cell2129.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2130:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked2130:cell2130.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2131:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked2131:cell2131.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2132:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked2132:cell2132.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2133:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked2133:cell2133.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2134:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked2134:cell2134.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2135:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked2135:cell2135.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2136:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked2136:cell2136.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2137:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked2137:cell2137.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2138:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.marked⟩
theorem checked2138:cell2138.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2139:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked2139:cell2139.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2140:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked2140:cell2140.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2141:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked2141:cell2141.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2142:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,4,0,some 0,514639,[],.ambient⟩
theorem checked2142:cell2142.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2143:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.marked⟩
theorem checked2143:cell2143.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2144:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.marked⟩
theorem checked2144:cell2144.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2145:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.marked⟩
theorem checked2145:cell2145.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2146:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked2146:cell2146.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2147:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,2049,some 4096,643299,[],.marked⟩
theorem checked2147:cell2147.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2148:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1537,some 2048,643299,[],.marked⟩
theorem checked2148:cell2148.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2149:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1025,some 1536,643299,[],.marked⟩
theorem checked2149:cell2149.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2150:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked2150:cell2150.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2151:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked2151:cell2151.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2152:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked2152:cell2152.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2153:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked2153:cell2153.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2154:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked2154:cell2154.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2155:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked2155:cell2155.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2156:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked2156:cell2156.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2157:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked2157:cell2157.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2158:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked2158:cell2158.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2159:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked2159:cell2159.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2160:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked2160:cell2160.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2161:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.marked⟩
theorem checked2161:cell2161.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2162:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked2162:cell2162.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2163:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked2163:cell2163.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2164:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,5,0,some 0,643299,[],.ambient⟩
theorem checked2164:cell2164.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2165:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,32769,none,771959,[],.marked⟩
theorem checked2165:cell2165.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2166:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,16385,some 32768,771959,[],.marked⟩
theorem checked2166:cell2166.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2167:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,8193,some 16384,771959,[],.marked⟩
theorem checked2167:cell2167.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2168:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,4097,some 8192,771959,[],.marked⟩
theorem checked2168:cell2168.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2169:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,2049,some 4096,771959,[],.marked⟩
theorem checked2169:cell2169.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2170:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1537,some 2048,771959,[],.marked⟩
theorem checked2170:cell2170.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2171:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1025,some 1536,771959,[],.marked⟩
theorem checked2171:cell2171.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2172:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,513,some 1024,771959,[Checkpoint.EarlyJoinOrdSources.row134],.marked⟩
theorem checked2172:cell2172.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2173:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,257,some 512,771959,[Checkpoint.EarlyJoinOrdSources.row133],.marked⟩
theorem checked2173:cell2173.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2174:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,161,some 256,771959,[Checkpoint.EarlyJoinOrdSources.row132],.marked⟩
theorem checked2174:cell2174.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2175:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,97,some 160,771959,[Checkpoint.EarlyJoinOrdSources.row131],.marked⟩
theorem checked2175:cell2175.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2176:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,65,some 96,771959,[Checkpoint.EarlyJoinOrdSources.row130],.marked⟩
theorem checked2176:cell2176.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2177:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,48,some 64,771959,[Checkpoint.EarlyJoinOrdSources.row129],.marked⟩
theorem checked2177:cell2177.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2178:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,36,some 47,771959,[Checkpoint.EarlyJoinOrdSources.row128],.marked⟩
theorem checked2178:cell2178.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2179:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,27,some 35,771959,[Checkpoint.EarlyJoinOrdSources.row127],.marked⟩
theorem checked2179:cell2179.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2180:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,21,some 26,771959,[Checkpoint.EarlyJoinOrdSources.row126],.marked⟩
theorem checked2180:cell2180.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2181:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,15,some 20,771959,[Checkpoint.EarlyJoinOrdSources.row125],.marked⟩
theorem checked2181:cell2181.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2182:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,10,some 14,771959,[Checkpoint.EarlyJoinOrdSources.row124],.marked⟩
theorem checked2182:cell2182.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2183:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,6,some 9,771959,[Checkpoint.EarlyJoinOrdSources.row123],.marked⟩
theorem checked2183:cell2183.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2184:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,3,some 5,771959,[Checkpoint.EarlyJoinOrdSources.row122],.surface⟩
theorem checked2184:cell2184.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2185:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,1,some 2,771959,[Checkpoint.EarlyJoinOrdSources.row121],.surface⟩
theorem checked2185:cell2185.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2186:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨22,22,9,6,0,some 0,771959,[],.ambient⟩
theorem checked2186:cell2186.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2187:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked2187:cell2187.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2188:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked2188:cell2188.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2189:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked2189:cell2189.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2190:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked2190:cell2190.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2191:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked2191:cell2191.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2192:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked2192:cell2192.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2193:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked2193:cell2193.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2194:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.marked⟩
theorem checked2194:cell2194.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2195:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.marked⟩
theorem checked2195:cell2195.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2196:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked2196:cell2196.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2197:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.marked⟩
theorem checked2197:cell2197.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2198:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked2198:cell2198.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2199:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked2199:cell2199.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2200:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,27,some 35,128659,[],.affine⟩
theorem checked2200:cell2200.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2201:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,21,some 26,128659,[],.affine⟩
theorem checked2201:cell2201.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2202:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,15,some 20,128659,[],.affine⟩
theorem checked2202:cell2202.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2203:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,10,some 14,128659,[],.affine⟩
theorem checked2203:cell2203.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2204:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,6,some 9,128659,[],.affine⟩
theorem checked2204:cell2204.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2205:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,3,some 5,128659,[],.affine⟩
theorem checked2205:cell2205.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2206:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,1,some 2,128659,[],.affine⟩
theorem checked2206:cell2206.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2207:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,1,0,some 0,128659,[],.affine⟩
theorem checked2207:cell2207.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2208:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked2208:cell2208.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2209:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked2209:cell2209.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2210:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked2210:cell2210.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2211:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked2211:cell2211.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2212:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked2212:cell2212.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2213:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40],.excluded⟩
theorem checked2213:cell2213.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2214:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.marked⟩
theorem checked2214:cell2214.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2215:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.marked⟩
theorem checked2215:cell2215.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2216:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked2216:cell2216.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2217:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked2217:cell2217.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2218:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked2218:cell2218.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2219:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked2219:cell2219.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2220:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked2220:cell2220.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2221:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,27,some 35,257319,[],.marked⟩
theorem checked2221:cell2221.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2222:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,21,some 26,257319,[],.surface⟩
theorem checked2222:cell2222.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2223:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,15,some 20,257319,[],.surface⟩
theorem checked2223:cell2223.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2224:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,10,some 14,257319,[],.surface⟩
theorem checked2224:cell2224.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2225:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,6,some 9,257319,[],.surface⟩
theorem checked2225:cell2225.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2226:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,3,some 5,257319,[],.surface⟩
theorem checked2226:cell2226.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2227:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,1,some 2,257319,[],.surface⟩
theorem checked2227:cell2227.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2228:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,2,0,some 0,257319,[],.ambient⟩
theorem checked2228:cell2228.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2229:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked2229:cell2229.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2230:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked2230:cell2230.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2231:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked2231:cell2231.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2232:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.excluded⟩
theorem checked2232:cell2232.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2233:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,2049,some 4096,385979,[Checkpoint.EarlyJoinOrdSources.row71],.marked⟩
theorem checked2233:cell2233.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2234:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,1025,some 2048,385979,[Checkpoint.EarlyJoinOrdSources.row69],.marked⟩
theorem checked2234:cell2234.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2235:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,513,some 1024,385979,[Checkpoint.EarlyJoinOrdSources.row68],.marked⟩
theorem checked2235:cell2235.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2236:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,257,some 512,385979,[Checkpoint.EarlyJoinOrdSources.row66,Checkpoint.EarlyJoinOrdSources.row67],.marked⟩
theorem checked2236:cell2236.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2237:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,161,some 256,385979,[Checkpoint.EarlyJoinOrdSources.row65],.marked⟩
theorem checked2237:cell2237.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2238:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,97,some 160,385979,[Checkpoint.EarlyJoinOrdSources.row64],.marked⟩
theorem checked2238:cell2238.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2239:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,65,some 96,385979,[Checkpoint.EarlyJoinOrdSources.row62],.marked⟩
theorem checked2239:cell2239.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2240:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,48,some 64,385979,[Checkpoint.EarlyJoinOrdSources.row60],.marked⟩
theorem checked2240:cell2240.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2241:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,36,some 47,385979,[Checkpoint.EarlyJoinOrdSources.row58],.marked⟩
theorem checked2241:cell2241.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdCells13. -/
section PackedOriginalSource








set_option Elab.async false

namespace Research6969.EarlyJoinOrdReceipts
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def cell2242:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,27,some 35,385979,[Checkpoint.EarlyJoinOrdSources.row56],.marked⟩
theorem checked2242:cell2242.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2243:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,21,some 26,385979,[Checkpoint.EarlyJoinOrdSources.row54],.marked⟩
theorem checked2243:cell2243.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2244:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,18,some 20,385979,[Checkpoint.EarlyJoinOrdSources.row53],.marked⟩
theorem checked2244:cell2244.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2245:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,17,some 17,385979,[Checkpoint.EarlyJoinOrdSources.row52],.surface⟩
theorem checked2245:cell2245.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2246:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,15,some 16,385979,[],.surface⟩
theorem checked2246:cell2246.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2247:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,13,some 14,385979,[],.surface⟩
theorem checked2247:cell2247.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2248:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,10,some 12,385979,[],.surface⟩
theorem checked2248:cell2248.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2249:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,6,some 9,385979,[],.surface⟩
theorem checked2249:cell2249.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2250:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,3,some 5,385979,[],.surface⟩
theorem checked2250:cell2250.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2251:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,1,some 2,385979,[],.surface⟩
theorem checked2251:cell2251.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2252:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,3,0,some 0,385979,[],.ambient⟩
theorem checked2252:cell2252.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2253:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,32769,none,514639,[Checkpoint.EarlyJoinOrdSources.row100],.marked⟩
theorem checked2253:cell2253.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2254:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,16385,some 32768,514639,[Checkpoint.EarlyJoinOrdSources.row99],.marked⟩
theorem checked2254:cell2254.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2255:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,8193,some 16384,514639,[Checkpoint.EarlyJoinOrdSources.row98],.marked⟩
theorem checked2255:cell2255.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2256:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,4097,some 8192,514639,[Checkpoint.EarlyJoinOrdSources.row97],.marked⟩
theorem checked2256:cell2256.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2257:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,2049,some 4096,514639,[Checkpoint.EarlyJoinOrdSources.row96],.marked⟩
theorem checked2257:cell2257.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2258:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,1025,some 2048,514639,[Checkpoint.EarlyJoinOrdSources.row94],.marked⟩
theorem checked2258:cell2258.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2259:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,513,some 1024,514639,[Checkpoint.EarlyJoinOrdSources.row92,Checkpoint.EarlyJoinOrdSources.row93],.marked⟩
theorem checked2259:cell2259.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2260:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,257,some 512,514639,[Checkpoint.EarlyJoinOrdSources.row91],.marked⟩
theorem checked2260:cell2260.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2261:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,161,some 256,514639,[Checkpoint.EarlyJoinOrdSources.row89],.marked⟩
theorem checked2261:cell2261.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2262:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,97,some 160,514639,[Checkpoint.EarlyJoinOrdSources.row87],.marked⟩
theorem checked2262:cell2262.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2263:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,65,some 96,514639,[Checkpoint.EarlyJoinOrdSources.row85],.marked⟩
theorem checked2263:cell2263.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2264:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,48,some 64,514639,[Checkpoint.EarlyJoinOrdSources.row84],.marked⟩
theorem checked2264:cell2264.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2265:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,36,some 47,514639,[Checkpoint.EarlyJoinOrdSources.row83],.marked⟩
theorem checked2265:cell2265.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2266:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,27,some 35,514639,[Checkpoint.EarlyJoinOrdSources.row82],.marked⟩
theorem checked2266:cell2266.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2267:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,21,some 26,514639,[Checkpoint.EarlyJoinOrdSources.row81],.marked⟩
theorem checked2267:cell2267.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2268:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,15,some 20,514639,[Checkpoint.EarlyJoinOrdSources.row80],.marked⟩
theorem checked2268:cell2268.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2269:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,10,some 14,514639,[Checkpoint.EarlyJoinOrdSources.row79],.marked⟩
theorem checked2269:cell2269.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2270:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,6,some 9,514639,[Checkpoint.EarlyJoinOrdSources.row78],.surface⟩
theorem checked2270:cell2270.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2271:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,3,some 5,514639,[Checkpoint.EarlyJoinOrdSources.row77],.surface⟩
theorem checked2271:cell2271.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2272:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,1,some 2,514639,[Checkpoint.EarlyJoinOrdSources.row76],.surface⟩
theorem checked2272:cell2272.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2273:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,4,0,some 0,514639,[],.ambient⟩
theorem checked2273:cell2273.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2274:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,32769,none,643299,[Checkpoint.EarlyJoinOrdSources.row120],.marked⟩
theorem checked2274:cell2274.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2275:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,16385,some 32768,643299,[Checkpoint.EarlyJoinOrdSources.row119],.marked⟩
theorem checked2275:cell2275.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2276:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,8193,some 16384,643299,[Checkpoint.EarlyJoinOrdSources.row118],.marked⟩
theorem checked2276:cell2276.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2277:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,4097,some 8192,643299,[Checkpoint.EarlyJoinOrdSources.row117],.marked⟩
theorem checked2277:cell2277.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2278:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,2049,some 4096,643299,[],.marked⟩
theorem checked2278:cell2278.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2279:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,1025,some 2048,643299,[],.marked⟩
theorem checked2279:cell2279.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2280:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,513,some 1024,643299,[Checkpoint.EarlyJoinOrdSources.row115],.marked⟩
theorem checked2280:cell2280.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2281:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,257,some 512,643299,[Checkpoint.EarlyJoinOrdSources.row113],.marked⟩
theorem checked2281:cell2281.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2282:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,161,some 256,643299,[Checkpoint.EarlyJoinOrdSources.row112],.marked⟩
theorem checked2282:cell2282.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2283:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,97,some 160,643299,[Checkpoint.EarlyJoinOrdSources.row111],.marked⟩
theorem checked2283:cell2283.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2284:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,65,some 96,643299,[Checkpoint.EarlyJoinOrdSources.row110],.marked⟩
theorem checked2284:cell2284.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2285:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,48,some 64,643299,[Checkpoint.EarlyJoinOrdSources.row109],.marked⟩
theorem checked2285:cell2285.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2286:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,36,some 47,643299,[Checkpoint.EarlyJoinOrdSources.row108],.marked⟩
theorem checked2286:cell2286.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2287:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,27,some 35,643299,[Checkpoint.EarlyJoinOrdSources.row107],.marked⟩
theorem checked2287:cell2287.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2288:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,21,some 26,643299,[Checkpoint.EarlyJoinOrdSources.row106],.marked⟩
theorem checked2288:cell2288.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2289:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,15,some 20,643299,[Checkpoint.EarlyJoinOrdSources.row105],.marked⟩
theorem checked2289:cell2289.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2290:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,10,some 14,643299,[Checkpoint.EarlyJoinOrdSources.row104],.marked⟩
theorem checked2290:cell2290.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2291:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,6,some 9,643299,[Checkpoint.EarlyJoinOrdSources.row103],.marked⟩
theorem checked2291:cell2291.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2292:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,3,some 5,643299,[Checkpoint.EarlyJoinOrdSources.row102],.surface⟩
theorem checked2292:cell2292.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2293:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,1,some 2,643299,[Checkpoint.EarlyJoinOrdSources.row101],.surface⟩
theorem checked2293:cell2293.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2294:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,5,0,some 0,643299,[],.ambient⟩
theorem checked2294:cell2294.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2295:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,32769,none,771959,[],.marked⟩
theorem checked2295:cell2295.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2296:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,16385,some 32768,771959,[],.marked⟩
theorem checked2296:cell2296.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2297:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,8193,some 16384,771959,[],.marked⟩
theorem checked2297:cell2297.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2298:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,4097,some 8192,771959,[],.marked⟩
theorem checked2298:cell2298.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2299:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,2049,some 4096,771959,[],.marked⟩
theorem checked2299:cell2299.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2300:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,1025,some 2048,771959,[],.marked⟩
theorem checked2300:cell2300.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2301:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,513,some 1024,771959,[Checkpoint.EarlyJoinOrdSources.row134],.marked⟩
theorem checked2301:cell2301.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2302:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,257,some 512,771959,[Checkpoint.EarlyJoinOrdSources.row133],.marked⟩
theorem checked2302:cell2302.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2303:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,161,some 256,771959,[Checkpoint.EarlyJoinOrdSources.row132],.marked⟩
theorem checked2303:cell2303.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2304:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,97,some 160,771959,[Checkpoint.EarlyJoinOrdSources.row131],.marked⟩
theorem checked2304:cell2304.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2305:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,65,some 96,771959,[Checkpoint.EarlyJoinOrdSources.row130],.marked⟩
theorem checked2305:cell2305.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2306:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,48,some 64,771959,[Checkpoint.EarlyJoinOrdSources.row129],.marked⟩
theorem checked2306:cell2306.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2307:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,36,some 47,771959,[Checkpoint.EarlyJoinOrdSources.row128],.marked⟩
theorem checked2307:cell2307.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2308:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,27,some 35,771959,[Checkpoint.EarlyJoinOrdSources.row127],.marked⟩
theorem checked2308:cell2308.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2309:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,21,some 26,771959,[Checkpoint.EarlyJoinOrdSources.row126],.marked⟩
theorem checked2309:cell2309.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2310:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,15,some 20,771959,[Checkpoint.EarlyJoinOrdSources.row125],.marked⟩
theorem checked2310:cell2310.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2311:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,10,some 14,771959,[Checkpoint.EarlyJoinOrdSources.row124],.marked⟩
theorem checked2311:cell2311.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2312:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,6,some 9,771959,[Checkpoint.EarlyJoinOrdSources.row123],.marked⟩
theorem checked2312:cell2312.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2313:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,3,some 5,771959,[Checkpoint.EarlyJoinOrdSources.row122],.surface⟩
theorem checked2313:cell2313.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2314:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,1,some 2,771959,[Checkpoint.EarlyJoinOrdSources.row121],.surface⟩
theorem checked2314:cell2314.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2315:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨23,24,9,6,0,some 0,771959,[],.ambient⟩
theorem checked2315:cell2315.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2316:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,32769,none,128659,[Checkpoint.EarlyJoinOrdSources.row14],.excluded⟩
theorem checked2316:cell2316.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2317:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,16385,some 32768,128659,[Checkpoint.EarlyJoinOrdSources.row13],.excluded⟩
theorem checked2317:cell2317.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2318:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,8193,some 16384,128659,[Checkpoint.EarlyJoinOrdSources.row12],.excluded⟩
theorem checked2318:cell2318.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2319:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,4097,some 8192,128659,[Checkpoint.EarlyJoinOrdSources.row11],.excluded⟩
theorem checked2319:cell2319.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2320:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,2049,some 4096,128659,[Checkpoint.EarlyJoinOrdSources.row10],.excluded⟩
theorem checked2320:cell2320.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2321:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,1025,some 2048,128659,[Checkpoint.EarlyJoinOrdSources.row9],.excluded⟩
theorem checked2321:cell2321.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2322:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,513,some 1024,128659,[Checkpoint.EarlyJoinOrdSources.row7,Checkpoint.EarlyJoinOrdSources.row8],.excluded⟩
theorem checked2322:cell2322.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2323:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,257,some 512,128659,[Checkpoint.EarlyJoinOrdSources.row6],.excluded⟩
theorem checked2323:cell2323.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2324:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,161,some 256,128659,[Checkpoint.EarlyJoinOrdSources.row5],.marked⟩
theorem checked2324:cell2324.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2325:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,97,some 160,128659,[Checkpoint.EarlyJoinOrdSources.row4],.marked⟩
theorem checked2325:cell2325.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2326:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,65,some 96,128659,[Checkpoint.EarlyJoinOrdSources.row3],.affine⟩
theorem checked2326:cell2326.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2327:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,48,some 64,128659,[Checkpoint.EarlyJoinOrdSources.row2],.affine⟩
theorem checked2327:cell2327.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2328:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,36,some 47,128659,[Checkpoint.EarlyJoinOrdSources.row0],.affine⟩
theorem checked2328:cell2328.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2329:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,27,some 35,128659,[],.affine⟩
theorem checked2329:cell2329.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2330:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,21,some 26,128659,[],.affine⟩
theorem checked2330:cell2330.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2331:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,15,some 20,128659,[],.affine⟩
theorem checked2331:cell2331.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2332:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,10,some 14,128659,[],.affine⟩
theorem checked2332:cell2332.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2333:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,6,some 9,128659,[],.affine⟩
theorem checked2333:cell2333.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2334:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,3,some 5,128659,[],.affine⟩
theorem checked2334:cell2334.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2335:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,1,some 2,128659,[],.affine⟩
theorem checked2335:cell2335.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2336:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,1,0,some 0,128659,[],.affine⟩
theorem checked2336:cell2336.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2337:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,32769,none,257319,[Checkpoint.EarlyJoinOrdSources.row46],.excluded⟩
theorem checked2337:cell2337.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2338:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,16385,some 32768,257319,[Checkpoint.EarlyJoinOrdSources.row45],.excluded⟩
theorem checked2338:cell2338.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2339:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,8193,some 16384,257319,[Checkpoint.EarlyJoinOrdSources.row44],.excluded⟩
theorem checked2339:cell2339.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2340:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,4097,some 8192,257319,[Checkpoint.EarlyJoinOrdSources.row43],.excluded⟩
theorem checked2340:cell2340.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2341:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,2049,some 4096,257319,[Checkpoint.EarlyJoinOrdSources.row42],.excluded⟩
theorem checked2341:cell2341.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2342:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,1025,some 2048,257319,[Checkpoint.EarlyJoinOrdSources.row40],.excluded⟩
theorem checked2342:cell2342.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2343:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,513,some 1024,257319,[Checkpoint.EarlyJoinOrdSources.row39],.excluded⟩
theorem checked2343:cell2343.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2344:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,257,some 512,257319,[Checkpoint.EarlyJoinOrdSources.row37,Checkpoint.EarlyJoinOrdSources.row38],.marked⟩
theorem checked2344:cell2344.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2345:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,161,some 256,257319,[Checkpoint.EarlyJoinOrdSources.row36],.marked⟩
theorem checked2345:cell2345.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2346:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,97,some 160,257319,[Checkpoint.EarlyJoinOrdSources.row33],.marked⟩
theorem checked2346:cell2346.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2347:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,65,some 96,257319,[Checkpoint.EarlyJoinOrdSources.row30],.marked⟩
theorem checked2347:cell2347.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2348:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,48,some 64,257319,[Checkpoint.EarlyJoinOrdSources.row23],.marked⟩
theorem checked2348:cell2348.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2349:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,36,some 47,257319,[Checkpoint.EarlyJoinOrdSources.row19],.marked⟩
theorem checked2349:cell2349.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2350:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,27,some 35,257319,[],.surface⟩
theorem checked2350:cell2350.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2351:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,21,some 26,257319,[],.surface⟩
theorem checked2351:cell2351.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2352:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,15,some 20,257319,[],.surface⟩
theorem checked2352:cell2352.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2353:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,10,some 14,257319,[],.surface⟩
theorem checked2353:cell2353.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2354:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,6,some 9,257319,[],.surface⟩
theorem checked2354:cell2354.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2355:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,3,some 5,257319,[],.surface⟩
theorem checked2355:cell2355.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2356:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,1,some 2,257319,[],.surface⟩
theorem checked2356:cell2356.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2357:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,2,0,some 0,257319,[],.ambient⟩
theorem checked2357:cell2357.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2358:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,32769,none,385979,[Checkpoint.EarlyJoinOrdSources.row75],.excluded⟩
theorem checked2358:cell2358.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2359:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,16385,some 32768,385979,[Checkpoint.EarlyJoinOrdSources.row74],.excluded⟩
theorem checked2359:cell2359.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2360:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,8193,some 16384,385979,[Checkpoint.EarlyJoinOrdSources.row73],.excluded⟩
theorem checked2360:cell2360.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
def cell2361:EarlyJoinOrdinaryCell.Row 2334 2411:=⟨25,27,9,3,4097,some 8192,385979,[Checkpoint.EarlyJoinOrdSources.row72],.excluded⟩
theorem checked2361:cell2361.check EarlyJoinOrdBooks.nearCubic41 336:=by decide +kernel
end Research6969.EarlyJoinOrdReceipts
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinOrdCells0_1c56aa75caa53c6e

-- merge9 module CP_EarlyJoinOrdRouteNear0
section Merged_CP_EarlyJoinOrdRouteNear0

set_option Elab.async false

set_option autoImplicit true
namespace Research6969.EarlyJoinOrdRouteNear0
open EarlyJoinOrdinaryRoute
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
private theorem leaf0:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,32769,none⟩:=
  plain EarlyJoinOrdReceipts.cell0 EarlyJoinOrdReceipts.checked0 (by decide) (by decide)
private theorem leaf1:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,16385,some 32768⟩:=
  plain EarlyJoinOrdReceipts.cell1 EarlyJoinOrdReceipts.checked1 (by decide) (by decide)
private theorem leaf2:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,8193,some 16384⟩:=
  plain EarlyJoinOrdReceipts.cell2 EarlyJoinOrdReceipts.checked2 (by decide) (by decide)
private theorem leaf3:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,4097,some 8192⟩:=
  plain EarlyJoinOrdReceipts.cell3 EarlyJoinOrdReceipts.checked3 (by decide) (by decide)
private theorem leaf4:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,2049,some 4096⟩:=
  plain EarlyJoinOrdReceipts.cell4 EarlyJoinOrdReceipts.checked4 (by decide) (by decide)
private theorem leaf5:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,1025,some 2048⟩:=
  plain EarlyJoinOrdReceipts.cell5 EarlyJoinOrdReceipts.checked5 (by decide) (by decide)
private theorem leaf6:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,513,some 1024⟩:=
  plain EarlyJoinOrdReceipts.cell6 EarlyJoinOrdReceipts.checked6 (by decide) (by decide)
private theorem leaf7:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,257,some 512⟩:=
  plain EarlyJoinOrdReceipts.cell7 EarlyJoinOrdReceipts.checked7 (by decide) (by decide)
private theorem leaf8:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,161,some 256⟩:=
  plain EarlyJoinOrdReceipts.cell8 EarlyJoinOrdReceipts.checked8 (by decide) (by decide)
private theorem leaf9:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,97,some 160⟩:=
  plain EarlyJoinOrdReceipts.cell9 EarlyJoinOrdReceipts.checked9 (by decide) (by decide)
private theorem leaf10:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,65,some 96⟩:=
  plain EarlyJoinOrdReceipts.cell10 EarlyJoinOrdReceipts.checked10 (by decide) (by decide)
private theorem leaf11:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,48,some 64⟩:=
  plain EarlyJoinOrdReceipts.cell11 EarlyJoinOrdReceipts.checked11 (by decide) (by decide)
private theorem leaf12:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,36,some 47⟩:=
  plain EarlyJoinOrdReceipts.cell12 EarlyJoinOrdReceipts.checked12 (by decide) (by decide)
private theorem leaf13:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,27,some 35⟩:=
  plain EarlyJoinOrdReceipts.cell13 EarlyJoinOrdReceipts.checked13 (by decide) (by decide)
private theorem leaf14:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,21,some 26⟩:=
  plain EarlyJoinOrdReceipts.cell14 EarlyJoinOrdReceipts.checked14 (by decide) (by decide)
private theorem leaf15:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,15,some 20⟩:=
  plain EarlyJoinOrdReceipts.cell15 EarlyJoinOrdReceipts.checked15 (by decide) (by decide)
private theorem leaf16:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,10,some 14⟩:=
  plain EarlyJoinOrdReceipts.cell16 EarlyJoinOrdReceipts.checked16 (by decide) (by decide)
private theorem leaf17:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,6,some 9⟩:=
  plain EarlyJoinOrdReceipts.cell17 EarlyJoinOrdReceipts.checked17 (by decide) (by decide)
private theorem leaf18:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,3,some 5⟩:=
  plain EarlyJoinOrdReceipts.cell18 EarlyJoinOrdReceipts.checked18 (by decide) (by decide)
private theorem leaf19:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,1,some 2⟩:=
  plain EarlyJoinOrdReceipts.cell19 EarlyJoinOrdReceipts.checked19 (by decide) (by decide)
private theorem leaf20:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,1,0,some 0⟩:=
  plain EarlyJoinOrdReceipts.cell20 EarlyJoinOrdReceipts.checked20 (by decide) (by decide)
private theorem leaf21:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,32769,none⟩:=
  plain EarlyJoinOrdReceipts.cell21 EarlyJoinOrdReceipts.checked21 (by decide) (by decide)
private theorem leaf22:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,16385,some 32768⟩:=
  plain EarlyJoinOrdReceipts.cell22 EarlyJoinOrdReceipts.checked22 (by decide) (by decide)
private theorem leaf23:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,8193,some 16384⟩:=
  plain EarlyJoinOrdReceipts.cell23 EarlyJoinOrdReceipts.checked23 (by decide) (by decide)
private theorem leaf24:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,4097,some 8192⟩:=
  plain EarlyJoinOrdReceipts.cell24 EarlyJoinOrdReceipts.checked24 (by decide) (by decide)
private theorem leaf25:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,2049,some 4096⟩:=
  plain EarlyJoinOrdReceipts.cell25 EarlyJoinOrdReceipts.checked25 (by decide) (by decide)
private theorem leaf26:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,1025,some 2048⟩:=
  plain EarlyJoinOrdReceipts.cell26 EarlyJoinOrdReceipts.checked26 (by decide) (by decide)
private theorem leaf27:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,513,some 1024⟩:=
  plain EarlyJoinOrdReceipts.cell27 EarlyJoinOrdReceipts.checked27 (by decide) (by decide)
private theorem leaf28:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,257,some 512⟩:=
  plain EarlyJoinOrdReceipts.cell28 EarlyJoinOrdReceipts.checked28 (by decide) (by decide)
private theorem leaf29:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,161,some 256⟩:=
  plain EarlyJoinOrdReceipts.cell29 EarlyJoinOrdReceipts.checked29 (by decide) (by decide)
private theorem leaf30:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,97,some 160⟩:=
  plain EarlyJoinOrdReceipts.cell30 EarlyJoinOrdReceipts.checked30 (by decide) (by decide)
private theorem leaf31:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,65,some 96⟩:=
  plain EarlyJoinOrdReceipts.cell31 EarlyJoinOrdReceipts.checked31 (by decide) (by decide)
private theorem leaf32:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,48,some 64⟩:=
  plain EarlyJoinOrdReceipts.cell32 EarlyJoinOrdReceipts.checked32 (by decide) (by decide)
private theorem leaf33:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,36,some 47⟩:=
  plain EarlyJoinOrdReceipts.cell33 EarlyJoinOrdReceipts.checked33 (by decide) (by decide)
private theorem leaf34:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,27,some 35⟩:=
  plain EarlyJoinOrdReceipts.cell34 EarlyJoinOrdReceipts.checked34 (by decide) (by decide)
private theorem leaf35:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,21,some 26⟩:=
  plain EarlyJoinOrdReceipts.cell35 EarlyJoinOrdReceipts.checked35 (by decide) (by decide)
private theorem leaf36:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,15,some 20⟩:=
  plain EarlyJoinOrdReceipts.cell36 EarlyJoinOrdReceipts.checked36 (by decide) (by decide)
private theorem leaf37:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,10,some 14⟩:=
  plain EarlyJoinOrdReceipts.cell37 EarlyJoinOrdReceipts.checked37 (by decide) (by decide)
private theorem leaf38:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,6,some 9⟩:=
  plain EarlyJoinOrdReceipts.cell38 EarlyJoinOrdReceipts.checked38 (by decide) (by decide)
private theorem leaf39:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,3,some 5⟩:=
  plain EarlyJoinOrdReceipts.cell39 EarlyJoinOrdReceipts.checked39 (by decide) (by decide)
private theorem leaf40:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,1,some 2⟩:=
  plain EarlyJoinOrdReceipts.cell40 EarlyJoinOrdReceipts.checked40 (by decide) (by decide)
private theorem leaf41:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,2,0,some 0⟩:=
  plain EarlyJoinOrdReceipts.cell41 EarlyJoinOrdReceipts.checked41 (by decide) (by decide)
private theorem leaf42:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,32769,none⟩:=
  plain EarlyJoinOrdReceipts.cell42 EarlyJoinOrdReceipts.checked42 (by decide) (by decide)
private theorem leaf43:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,16385,some 32768⟩:=
  plain EarlyJoinOrdReceipts.cell43 EarlyJoinOrdReceipts.checked43 (by decide) (by decide)
private theorem leaf44:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,8193,some 16384⟩:=
  plain EarlyJoinOrdReceipts.cell44 EarlyJoinOrdReceipts.checked44 (by decide) (by decide)
private theorem leaf45:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,4097,some 8192⟩:=
  plain EarlyJoinOrdReceipts.cell45 EarlyJoinOrdReceipts.checked45 (by decide) (by decide)
private theorem leaf46:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,2049,some 4096⟩:=
  plain EarlyJoinOrdReceipts.cell46 EarlyJoinOrdReceipts.checked46 (by decide) (by decide)
private theorem leaf47:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,1025,some 2048⟩:=
  plain EarlyJoinOrdReceipts.cell47 EarlyJoinOrdReceipts.checked47 (by decide) (by decide)
private theorem leaf48:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,513,some 1024⟩:=
  plain EarlyJoinOrdReceipts.cell48 EarlyJoinOrdReceipts.checked48 (by decide) (by decide)
private theorem leaf49:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,257,some 512⟩:=
  plain EarlyJoinOrdReceipts.cell49 EarlyJoinOrdReceipts.checked49 (by decide) (by decide)
private theorem leaf50:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,161,some 256⟩:=
  plain EarlyJoinOrdReceipts.cell50 EarlyJoinOrdReceipts.checked50 (by decide) (by decide)
private theorem leaf51:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,97,some 160⟩:=
  plain EarlyJoinOrdReceipts.cell51 EarlyJoinOrdReceipts.checked51 (by decide) (by decide)
private theorem leaf52:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,65,some 96⟩:=
  plain EarlyJoinOrdReceipts.cell52 EarlyJoinOrdReceipts.checked52 (by decide) (by decide)
private theorem leaf53:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,48,some 64⟩:=
  plain EarlyJoinOrdReceipts.cell53 EarlyJoinOrdReceipts.checked53 (by decide) (by decide)
private theorem leaf54:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,36,some 47⟩:=
  plain EarlyJoinOrdReceipts.cell54 EarlyJoinOrdReceipts.checked54 (by decide) (by decide)
private theorem leaf55:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,27,some 35⟩:=
  plain EarlyJoinOrdReceipts.cell55 EarlyJoinOrdReceipts.checked55 (by decide) (by decide)
private theorem leaf56:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,21,some 26⟩:=
  plain EarlyJoinOrdReceipts.cell56 EarlyJoinOrdReceipts.checked56 (by decide) (by decide)
private theorem leaf57:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,15,some 20⟩:=
  plain EarlyJoinOrdReceipts.cell57 EarlyJoinOrdReceipts.checked57 (by decide) (by decide)
private theorem leaf58:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,13,some 14⟩:=
  plain EarlyJoinOrdReceipts.cell58 EarlyJoinOrdReceipts.checked58 (by decide) (by decide)
private theorem leaf59:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,10,some 12⟩:=
  plain EarlyJoinOrdReceipts.cell59 EarlyJoinOrdReceipts.checked59 (by decide) (by decide)
private theorem leaf60:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,6,some 9⟩:=
  plain EarlyJoinOrdReceipts.cell60 EarlyJoinOrdReceipts.checked60 (by decide) (by decide)
private theorem leaf61:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,3,some 5⟩:=
  plain EarlyJoinOrdReceipts.cell61 EarlyJoinOrdReceipts.checked61 (by decide) (by decide)
private theorem leaf62:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,1,some 2⟩:=
  plain EarlyJoinOrdReceipts.cell62 EarlyJoinOrdReceipts.checked62 (by decide) (by decide)
private theorem leaf63:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,3,0,some 0⟩:=
  plain EarlyJoinOrdReceipts.cell63 EarlyJoinOrdReceipts.checked63 (by decide) (by decide)
private theorem leaf64:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,32769,none⟩:=
  plain EarlyJoinOrdReceipts.cell64 EarlyJoinOrdReceipts.checked64 (by decide) (by decide)
private theorem leaf65:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,16385,some 32768⟩:=
  plain EarlyJoinOrdReceipts.cell65 EarlyJoinOrdReceipts.checked65 (by decide) (by decide)
private theorem leaf66:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,8193,some 16384⟩:=
  plain EarlyJoinOrdReceipts.cell66 EarlyJoinOrdReceipts.checked66 (by decide) (by decide)
private theorem leaf67:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,4097,some 8192⟩:=
  plain EarlyJoinOrdReceipts.cell67 EarlyJoinOrdReceipts.checked67 (by decide) (by decide)
private theorem leaf68:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,2049,some 4096⟩:=
  plain EarlyJoinOrdReceipts.cell68 EarlyJoinOrdReceipts.checked68 (by decide) (by decide)
private theorem leaf69:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,1025,some 2048⟩:=
  plain EarlyJoinOrdReceipts.cell69 EarlyJoinOrdReceipts.checked69 (by decide) (by decide)
private theorem leaf70:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,513,some 1024⟩:=
  plain EarlyJoinOrdReceipts.cell70 EarlyJoinOrdReceipts.checked70 (by decide) (by decide)
private theorem leaf71:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,257,some 512⟩:=
  plain EarlyJoinOrdReceipts.cell71 EarlyJoinOrdReceipts.checked71 (by decide) (by decide)
private theorem leaf72:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,161,some 256⟩:=
  plain EarlyJoinOrdReceipts.cell72 EarlyJoinOrdReceipts.checked72 (by decide) (by decide)
private theorem leaf73:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,97,some 160⟩:=
  plain EarlyJoinOrdReceipts.cell73 EarlyJoinOrdReceipts.checked73 (by decide) (by decide)
private theorem leaf74:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,65,some 96⟩:=
  plain EarlyJoinOrdReceipts.cell74 EarlyJoinOrdReceipts.checked74 (by decide) (by decide)
private theorem leaf75:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,48,some 64⟩:=
  plain EarlyJoinOrdReceipts.cell75 EarlyJoinOrdReceipts.checked75 (by decide) (by decide)
private theorem leaf76:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,36,some 47⟩:=
  plain EarlyJoinOrdReceipts.cell76 EarlyJoinOrdReceipts.checked76 (by decide) (by decide)
private theorem leaf77:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,27,some 35⟩:=
  plain EarlyJoinOrdReceipts.cell77 EarlyJoinOrdReceipts.checked77 (by decide) (by decide)
private theorem leaf78:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,21,some 26⟩:=
  plain EarlyJoinOrdReceipts.cell78 EarlyJoinOrdReceipts.checked78 (by decide) (by decide)
private theorem leaf79:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,15,some 20⟩:=
  plain EarlyJoinOrdReceipts.cell79 EarlyJoinOrdReceipts.checked79 (by decide) (by decide)
private theorem leaf80:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,10,some 14⟩:=
  plain EarlyJoinOrdReceipts.cell80 EarlyJoinOrdReceipts.checked80 (by decide) (by decide)
private theorem leaf81:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,6,some 9⟩:=
  plain EarlyJoinOrdReceipts.cell81 EarlyJoinOrdReceipts.checked81 (by decide) (by decide)
private theorem leaf82:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,3,some 5⟩:=
  plain EarlyJoinOrdReceipts.cell82 EarlyJoinOrdReceipts.checked82 (by decide) (by decide)
private theorem leaf83:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,1,some 2⟩:=
  plain EarlyJoinOrdReceipts.cell83 EarlyJoinOrdReceipts.checked83 (by decide) (by decide)
private theorem leaf84:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,4,0,some 0⟩:=
  plain EarlyJoinOrdReceipts.cell84 EarlyJoinOrdReceipts.checked84 (by decide) (by decide)
private theorem leaf85:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,32769,none⟩:=
  plain EarlyJoinOrdReceipts.cell85 EarlyJoinOrdReceipts.checked85 (by decide) (by decide)
private theorem leaf86:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,16385,some 32768⟩:=
  plain EarlyJoinOrdReceipts.cell86 EarlyJoinOrdReceipts.checked86 (by decide) (by decide)
private theorem leaf87:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,8193,some 16384⟩:=
  plain EarlyJoinOrdReceipts.cell87 EarlyJoinOrdReceipts.checked87 (by decide) (by decide)
private theorem leaf88:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,4097,some 8192⟩:=
  plain EarlyJoinOrdReceipts.cell88 EarlyJoinOrdReceipts.checked88 (by decide) (by decide)
private theorem leaf89:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,2049,some 4096⟩:=
  power _ 643299 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered1 (by decide) (by decide) (by decide)
private theorem leaf90:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,1537,some 2048⟩:=
  power _ 643299 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered0 (by decide) (by decide) (by decide)
private theorem leaf91:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,1025,some 1536⟩:=
  plain EarlyJoinOrdReceipts.cell89 EarlyJoinOrdReceipts.checked89 (by decide) (by decide)
private theorem leaf92:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,513,some 1024⟩:=
  plain EarlyJoinOrdReceipts.cell90 EarlyJoinOrdReceipts.checked90 (by decide) (by decide)
private theorem leaf93:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,257,some 512⟩:=
  plain EarlyJoinOrdReceipts.cell91 EarlyJoinOrdReceipts.checked91 (by decide) (by decide)
private theorem leaf94:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,161,some 256⟩:=
  plain EarlyJoinOrdReceipts.cell92 EarlyJoinOrdReceipts.checked92 (by decide) (by decide)
private theorem leaf95:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,97,some 160⟩:=
  plain EarlyJoinOrdReceipts.cell93 EarlyJoinOrdReceipts.checked93 (by decide) (by decide)
private theorem leaf96:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,65,some 96⟩:=
  plain EarlyJoinOrdReceipts.cell94 EarlyJoinOrdReceipts.checked94 (by decide) (by decide)
private theorem leaf97:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,48,some 64⟩:=
  plain EarlyJoinOrdReceipts.cell95 EarlyJoinOrdReceipts.checked95 (by decide) (by decide)
private theorem leaf98:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,36,some 47⟩:=
  plain EarlyJoinOrdReceipts.cell96 EarlyJoinOrdReceipts.checked96 (by decide) (by decide)
private theorem leaf99:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,27,some 35⟩:=
  plain EarlyJoinOrdReceipts.cell97 EarlyJoinOrdReceipts.checked97 (by decide) (by decide)
private theorem leaf100:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,21,some 26⟩:=
  plain EarlyJoinOrdReceipts.cell98 EarlyJoinOrdReceipts.checked98 (by decide) (by decide)
private theorem leaf101:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,15,some 20⟩:=
  plain EarlyJoinOrdReceipts.cell99 EarlyJoinOrdReceipts.checked99 (by decide) (by decide)
private theorem leaf102:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,10,some 14⟩:=
  plain EarlyJoinOrdReceipts.cell100 EarlyJoinOrdReceipts.checked100 (by decide) (by decide)
private theorem leaf103:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,6,some 9⟩:=
  plain EarlyJoinOrdReceipts.cell101 EarlyJoinOrdReceipts.checked101 (by decide) (by decide)
private theorem leaf104:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,3,some 5⟩:=
  plain EarlyJoinOrdReceipts.cell102 EarlyJoinOrdReceipts.checked102 (by decide) (by decide)
private theorem leaf105:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,1,some 2⟩:=
  plain EarlyJoinOrdReceipts.cell103 EarlyJoinOrdReceipts.checked103 (by decide) (by decide)
private theorem leaf106:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,5,0,some 0⟩:=
  plain EarlyJoinOrdReceipts.cell104 EarlyJoinOrdReceipts.checked104 (by decide) (by decide)
private theorem leaf107:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,32769,none⟩:=
  power _ 771959 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered7 (by decide) (by decide) (by decide)
private theorem leaf108:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,16385,some 32768⟩:=
  power _ 771959 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered6 (by decide) (by decide) (by decide)
private theorem leaf109:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,8193,some 16384⟩:=
  power _ 771959 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered5 (by decide) (by decide) (by decide)
private theorem leaf110:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,4097,some 8192⟩:=
  power _ 771959 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered4 (by decide) (by decide) (by decide)
private theorem leaf111:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,2049,some 4096⟩:=
  power _ 771959 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered3 (by decide) (by decide) (by decide)
private theorem leaf112:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,1537,some 2048⟩:=
  power _ 771959 (by decide) Checkpoint.EarlyJoinPower.Receipt.covered2 (by decide) (by decide) (by decide)
private theorem leaf113:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,1025,some 1536⟩:=
  plain EarlyJoinOrdReceipts.cell105 EarlyJoinOrdReceipts.checked105 (by decide) (by decide)
private theorem leaf114:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,513,some 1024⟩:=
  plain EarlyJoinOrdReceipts.cell106 EarlyJoinOrdReceipts.checked106 (by decide) (by decide)
private theorem leaf115:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,257,some 512⟩:=
  plain EarlyJoinOrdReceipts.cell107 EarlyJoinOrdReceipts.checked107 (by decide) (by decide)
private theorem leaf116:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,161,some 256⟩:=
  plain EarlyJoinOrdReceipts.cell108 EarlyJoinOrdReceipts.checked108 (by decide) (by decide)
private theorem leaf117:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,97,some 160⟩:=
  plain EarlyJoinOrdReceipts.cell109 EarlyJoinOrdReceipts.checked109 (by decide) (by decide)
private theorem leaf118:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,65,some 96⟩:=
  plain EarlyJoinOrdReceipts.cell110 EarlyJoinOrdReceipts.checked110 (by decide) (by decide)
private theorem leaf119:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,48,some 64⟩:=
  plain EarlyJoinOrdReceipts.cell111 EarlyJoinOrdReceipts.checked111 (by decide) (by decide)
private theorem leaf120:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,36,some 47⟩:=
  plain EarlyJoinOrdReceipts.cell112 EarlyJoinOrdReceipts.checked112 (by decide) (by decide)
private theorem leaf121:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,27,some 35⟩:=
  plain EarlyJoinOrdReceipts.cell113 EarlyJoinOrdReceipts.checked113 (by decide) (by decide)
private theorem leaf122:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,21,some 26⟩:=
  plain EarlyJoinOrdReceipts.cell114 EarlyJoinOrdReceipts.checked114 (by decide) (by decide)
private theorem leaf123:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,15,some 20⟩:=
  plain EarlyJoinOrdReceipts.cell115 EarlyJoinOrdReceipts.checked115 (by decide) (by decide)
private theorem leaf124:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,10,some 14⟩:=
  plain EarlyJoinOrdReceipts.cell116 EarlyJoinOrdReceipts.checked116 (by decide) (by decide)
private theorem leaf125:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,6,some 9⟩:=
  plain EarlyJoinOrdReceipts.cell117 EarlyJoinOrdReceipts.checked117 (by decide) (by decide)
private theorem leaf126:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,3,some 5⟩:=
  plain EarlyJoinOrdReceipts.cell118 EarlyJoinOrdReceipts.checked118 (by decide) (by decide)
private theorem leaf127:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,1,some 2⟩:=
  plain EarlyJoinOrdReceipts.cell119 EarlyJoinOrdReceipts.checked119 (by decide) (by decide)
private theorem leaf128:Done 2334 2411 EarlyJoinOrdBooks.near 351 ⟨22,22,9,6,0,some 0⟩:=
  plain EarlyJoinOrdReceipts.cell120 EarlyJoinOrdReceipts.checked120 (by decide) (by decide)
private theorem tail1_32769:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 32769:=leaf0
private theorem tail1_16385:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 16385:=join leaf1 tail1_32769
private theorem tail1_8193:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 8193:=join leaf2 tail1_16385
private theorem tail1_4097:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 4097:=join leaf3 tail1_8193
private theorem tail1_2049:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 2049:=join leaf4 tail1_4097
private theorem tail1_1025:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 1025:=join leaf5 tail1_2049
private theorem tail1_513:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 513:=join leaf6 tail1_1025
private theorem tail1_257:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 257:=join leaf7 tail1_513
private theorem tail1_161:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 161:=join leaf8 tail1_257
private theorem tail1_97:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 97:=join leaf9 tail1_161
private theorem tail1_65:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 65:=join leaf10 tail1_97
private theorem tail1_48:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 48:=join leaf11 tail1_65
private theorem tail1_36:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 36:=join leaf12 tail1_48
private theorem tail1_27:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 27:=join leaf13 tail1_36
private theorem tail1_21:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 21:=join leaf14 tail1_27
private theorem tail1_15:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 15:=join leaf15 tail1_21
private theorem tail1_10:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 10:=join leaf16 tail1_15
private theorem tail1_6:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 6:=join leaf17 tail1_10
private theorem tail1_3:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 3:=join leaf18 tail1_6
private theorem tail1_1:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 1:=join leaf19 tail1_3
private theorem tail1_0:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 1 0:=join leaf20 tail1_1
private theorem tail2_32769:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 32769:=leaf21
private theorem tail2_16385:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 16385:=join leaf22 tail2_32769
private theorem tail2_8193:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 8193:=join leaf23 tail2_16385
private theorem tail2_4097:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 4097:=join leaf24 tail2_8193
private theorem tail2_2049:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 2049:=join leaf25 tail2_4097
private theorem tail2_1025:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 1025:=join leaf26 tail2_2049
private theorem tail2_513:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 513:=join leaf27 tail2_1025
private theorem tail2_257:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 257:=join leaf28 tail2_513
private theorem tail2_161:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 161:=join leaf29 tail2_257
private theorem tail2_97:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 97:=join leaf30 tail2_161
private theorem tail2_65:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 65:=join leaf31 tail2_97
private theorem tail2_48:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 48:=join leaf32 tail2_65
private theorem tail2_36:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 36:=join leaf33 tail2_48
private theorem tail2_27:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 27:=join leaf34 tail2_36
private theorem tail2_21:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 21:=join leaf35 tail2_27
private theorem tail2_15:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 15:=join leaf36 tail2_21
private theorem tail2_10:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 10:=join leaf37 tail2_15
private theorem tail2_6:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 6:=join leaf38 tail2_10
private theorem tail2_3:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 3:=join leaf39 tail2_6
private theorem tail2_1:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 1:=join leaf40 tail2_3
private theorem tail2_0:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 2 0:=join leaf41 tail2_1
private theorem tail3_32769:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 32769:=leaf42
private theorem tail3_16385:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 16385:=join leaf43 tail3_32769
private theorem tail3_8193:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 8193:=join leaf44 tail3_16385
private theorem tail3_4097:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 4097:=join leaf45 tail3_8193
private theorem tail3_2049:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 2049:=join leaf46 tail3_4097
private theorem tail3_1025:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 1025:=join leaf47 tail3_2049
private theorem tail3_513:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 513:=join leaf48 tail3_1025
private theorem tail3_257:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 257:=join leaf49 tail3_513
private theorem tail3_161:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 161:=join leaf50 tail3_257
private theorem tail3_97:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 97:=join leaf51 tail3_161
private theorem tail3_65:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 65:=join leaf52 tail3_97
private theorem tail3_48:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 48:=join leaf53 tail3_65
private theorem tail3_36:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 36:=join leaf54 tail3_48
private theorem tail3_27:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 27:=join leaf55 tail3_36
private theorem tail3_21:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 21:=join leaf56 tail3_27
private theorem tail3_15:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 15:=join leaf57 tail3_21
private theorem tail3_13:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 13:=join leaf58 tail3_15
private theorem tail3_10:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 10:=join leaf59 tail3_13
private theorem tail3_6:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 6:=join leaf60 tail3_10
private theorem tail3_3:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 3:=join leaf61 tail3_6
private theorem tail3_1:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 1:=join leaf62 tail3_3
private theorem tail3_0:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 3 0:=join leaf63 tail3_1
private theorem tail4_32769:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 32769:=leaf64
private theorem tail4_16385:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 16385:=join leaf65 tail4_32769
private theorem tail4_8193:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 8193:=join leaf66 tail4_16385
private theorem tail4_4097:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 4097:=join leaf67 tail4_8193
private theorem tail4_2049:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 2049:=join leaf68 tail4_4097
private theorem tail4_1025:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 1025:=join leaf69 tail4_2049
private theorem tail4_513:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 513:=join leaf70 tail4_1025
private theorem tail4_257:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 257:=join leaf71 tail4_513
private theorem tail4_161:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 161:=join leaf72 tail4_257
private theorem tail4_97:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 97:=join leaf73 tail4_161
private theorem tail4_65:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 65:=join leaf74 tail4_97
private theorem tail4_48:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 48:=join leaf75 tail4_65
private theorem tail4_36:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 36:=join leaf76 tail4_48
private theorem tail4_27:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 27:=join leaf77 tail4_36
private theorem tail4_21:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 21:=join leaf78 tail4_27
private theorem tail4_15:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 15:=join leaf79 tail4_21
private theorem tail4_10:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 10:=join leaf80 tail4_15
private theorem tail4_6:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 6:=join leaf81 tail4_10
private theorem tail4_3:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 3:=join leaf82 tail4_6
private theorem tail4_1:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 1:=join leaf83 tail4_3
private theorem tail4_0:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 4 0:=join leaf84 tail4_1
private theorem tail5_32769:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 32769:=leaf85
private theorem tail5_16385:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 16385:=join leaf86 tail5_32769
private theorem tail5_8193:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 8193:=join leaf87 tail5_16385
private theorem tail5_4097:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 4097:=join leaf88 tail5_8193
private theorem tail5_2049:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 2049:=join leaf89 tail5_4097
private theorem tail5_1537:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 1537:=join leaf90 tail5_2049
private theorem tail5_1025:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 1025:=join leaf91 tail5_1537
private theorem tail5_513:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 513:=join leaf92 tail5_1025
private theorem tail5_257:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 257:=join leaf93 tail5_513
private theorem tail5_161:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 161:=join leaf94 tail5_257
private theorem tail5_97:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 97:=join leaf95 tail5_161
private theorem tail5_65:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 65:=join leaf96 tail5_97
private theorem tail5_48:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 48:=join leaf97 tail5_65
private theorem tail5_36:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 36:=join leaf98 tail5_48
private theorem tail5_27:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 27:=join leaf99 tail5_36
private theorem tail5_21:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 21:=join leaf100 tail5_27
private theorem tail5_15:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 15:=join leaf101 tail5_21
private theorem tail5_10:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 10:=join leaf102 tail5_15
private theorem tail5_6:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 6:=join leaf103 tail5_10
private theorem tail5_3:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 3:=join leaf104 tail5_6
private theorem tail5_1:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 1:=join leaf105 tail5_3
private theorem tail5_0:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 5 0:=join leaf106 tail5_1
private theorem tail6_32769:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 32769:=leaf107
private theorem tail6_16385:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 16385:=join leaf108 tail6_32769
private theorem tail6_8193:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 8193:=join leaf109 tail6_16385
private theorem tail6_4097:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 4097:=join leaf110 tail6_8193
private theorem tail6_2049:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 2049:=join leaf111 tail6_4097
private theorem tail6_1537:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 1537:=join leaf112 tail6_2049
private theorem tail6_1025:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 1025:=join leaf113 tail6_1537
private theorem tail6_513:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 513:=join leaf114 tail6_1025
private theorem tail6_257:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 257:=join leaf115 tail6_513
private theorem tail6_161:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 161:=join leaf116 tail6_257
private theorem tail6_97:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 97:=join leaf117 tail6_161
private theorem tail6_65:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 65:=join leaf118 tail6_97
private theorem tail6_48:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 48:=join leaf119 tail6_65
private theorem tail6_36:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 36:=join leaf120 tail6_48
private theorem tail6_27:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 27:=join leaf121 tail6_36
private theorem tail6_21:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 21:=join leaf122 tail6_27
private theorem tail6_15:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 15:=join leaf123 tail6_21
private theorem tail6_10:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 10:=join leaf124 tail6_15
private theorem tail6_6:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 6:=join leaf125 tail6_10
private theorem tail6_3:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 3:=join leaf126 tail6_6
private theorem tail6_1:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 1:=join leaf127 tail6_3
private theorem tail6_0:Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 6 0:=join leaf128 tail6_1
theorem allDegrees (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail 2334 2411 EarlyJoinOrdBooks.near 351 22 22 9 a 0:=by
  interval_cases a
  · exact tail1_0
  · exact tail2_0
  · exact tail3_0
  · exact tail4_0
  · exact tail5_0
  · exact tail6_0
end Research6969.EarlyJoinOrdRouteNear0

end Merged_CP_EarlyJoinOrdRouteNear0
