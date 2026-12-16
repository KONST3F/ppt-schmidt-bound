import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier200 : LocalCover 1 ⟨1/64,1/32,91/120,49/60,25/32,15/16⟩ := coverOfChecked ⟨decode "BDbEDcE", by decide +kernel⟩
theorem frontier201 : LocalCover 1 ⟨0,1/32,7/10,49/60,15/16,5/4⟩ := coverOfChecked ⟨decode "BDaXBTEEDaE", by decide +kernel⟩
end PPT.Five
