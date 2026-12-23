import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100000110 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 385350655) (.splitQ (.vertex 1458830335) (.vertex 385350655))) (.splitP (.vertex 385350655) (.vertex 1458830335))) (.splitE (.vertex 385088511) (.splitP (.vertex 385350655) (.vertex 1458830335))))
theorem AllVertexPart_r01100000110 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100000110 _ (by decide +kernel)
#print axioms AllVertexPart_r01100000110
private def cert_AllVertexPart_r01100000111 : BernAllVtxCert := (.vertex 385348607)
theorem AllVertexPart_r01100000111 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100000111 _ (by decide +kernel)
#print axioms AllVertexPart_r01100000111
end FourBernoulliIntervals
