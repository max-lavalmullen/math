import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0110010000000 : BernAllVtxCert := (.splitP (.vertex 385088511) (.splitQ (.vertex 1425275903) (.splitZ (.splitE (.splitP (.vertex 385088511) (.vertex 351534079)) (.vertex 351534079)) (.vertex 351534079))))
theorem AllVertexPart_r0110010000000 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨211106232532992,246290604621824⟩,⟨140737488355328,175921860444160⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010000000 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010000000
private def cert_AllVertexPart_r0110010000001 : BernAllVtxCert := (.splitP (.splitQ (.vertex 1458830335) (.vertex 385088511)) (.vertex 351534079))
theorem AllVertexPart_r0110010000001 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨211106232532992,246290604621824⟩,⟨140737488355328,175921860444160⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010000001 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010000001
private def cert_AllVertexPart_r011001000001 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r011001000001 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨211106232532992,246290604621824⟩,⟨140737488355328,175921860444160⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000001 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000001
private def cert_AllVertexPart_r01100100001000 : BernAllVtxCert := (.vertex 385086463)
theorem AllVertexPart_r01100100001000 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨211106232532992,228698418577408⟩,⟨175921860444160,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100001000 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100001000
end FourBernoulliIntervals
