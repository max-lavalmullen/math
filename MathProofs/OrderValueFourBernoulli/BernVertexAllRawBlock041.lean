import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001000111 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.splitZ (.splitE (.vertex 343143423) (.vertex 343145471)) .sym) (.vertex 477361151)) .sym) (.splitP (.splitQ (.vertex 485751807) (.vertex 477361151)) .sym))
theorem AllVertexPart_r011001000111 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨246290604621824,281474976710656⟩,⟨175921860444160,211106232532992⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000111 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000111
private def cert_AllVertexPart_r01100100100 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ (.vertex 1458830335) (.vertex 385088511)) (.splitQ (.vertex 1425275903) (.vertex 385088511))) (.vertex 1425275903)) (.splitE (.vertex 351534079) (.vertex 1425275903)))
theorem AllVertexPart_r01100100100 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨211106232532992,246290604621824⟩,⟨140737488355328,175921860444160⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100100 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100100
end FourBernoulliIntervals
