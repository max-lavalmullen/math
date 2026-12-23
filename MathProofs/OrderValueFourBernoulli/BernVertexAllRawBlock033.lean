import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100100001011 : BernAllVtxCert := (.splitQ (.splitZ (.splitE (.splitP (.splitQ (.vertex 385088511) (.vertex 385086463)) (.splitQ (.vertex 351534079) (.vertex 351532031))) (.vertex 351532031)) (.vertex 351532031)) (.vertex 376697855))
theorem AllVertexPart_r01100100001011 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨228698418577408,246290604621824⟩,⟨175921860444160,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100001011 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100001011
private def cert_AllVertexPart_r011001000011 : BernAllVtxCert := (.vertex 343143423)
theorem AllVertexPart_r011001000011 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨211106232532992,246290604621824⟩,⟨175921860444160,211106232532992⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000011 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000011
private def cert_AllVertexPart_r01100100010 : BernAllVtxCert := (.splitZ (.vertex 351534079) (.splitE (.splitP (.vertex 351534079) .sym) (.splitP (.vertex 351534079) .sym)))
theorem AllVertexPart_r01100100010 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨246290604621824,281474976710656⟩,⟨140737488355328,175921860444160⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100010 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100010
end FourBernoulliIntervals
