import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨17/1024,9/512,49/60,105/128,65/128,135/256⟩ := coverOfChecked ⟨decode "XBDbbcBDbbDba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨17/1024,9/512,105/128,791/960,65/128,135/256⟩ := coverOfChecked ⟨decode "XBbbBba", by decide +kernel⟩
theorem frontier172 : LocalCover 1 ⟨17/1024,9/512,49/60,791/960,65/128,135/256⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
end PPT.Five
