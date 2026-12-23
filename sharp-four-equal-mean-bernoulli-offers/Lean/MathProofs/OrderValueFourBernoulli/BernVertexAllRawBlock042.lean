import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100100101 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 385086463) (.vertex 351532031)) (.splitP (.vertex 385086463) (.vertex 351532031))) (.vertex 343143423))
theorem AllVertexPart_r01100100101 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨211106232532992,246290604621824⟩,⟨175921860444160,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100101 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100101
private def cert_AllVertexPart_r01100100110 : BernAllVtxCert := (.splitZ (.vertex 1425275903) (.splitE (.splitP (.splitQ (.vertex 1425275903) (.vertex 351534079)) .sym) (.vertex 1425275903)))
theorem AllVertexPart_r01100100110 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨246290604621824,281474976710656⟩,⟨140737488355328,175921860444160⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100110 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100110
end FourBernoulliIntervals
