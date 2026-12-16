import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,125/256,255/512⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,255/512,65/128⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
theorem frontier135 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,125/256,65/128⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
end PPT.Five
